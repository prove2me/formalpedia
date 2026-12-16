-- Prove2me | solution 1 for OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Build.toolkit_q846
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T15:42:15.185496+00:00
-- url     : https://prove2.me/submissions/83b7df83-b8e2-4b61-8907-8fe980eab0ff

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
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
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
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
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_20.hex_e2.Def_OAIQ846ER022
import Definitions.hex_ab.hex_eb.Def_OAIQ846ER034
import Definitions.hex_1b.hex_1e.Def_OAIQ846ER035

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Label_Holds
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.instFiniteSpace _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

lemma pair (hx : V.Holds s x) (hy : V.Holds s y) :
    V.Holds s (fun e => (x e, y e)) :=
  hx.combine hy fun _ _ ex ey => Prod.ext ex ey

end Holds

namespace HoldsOn
variable {S : Set Plane}

lemma pair (hx : V.HoldsOn S x) (hy : V.HoldsOn S y) :
    V.HoldsOn S (fun e => (x e, y e)) :=
  fun s hs => (hx s hs).pair (hy s hs)

end HoldsOn

end View
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_View_Basic
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.instFiniteSpace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Basic view identities and monotonicity

We often have definitional implications/equalities of the local
relations, but views bundle additional properties. This API lets one
work either at the level of views (e.g. as a semilattice), or at the
level of local data by reducing to `rel`.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View

variable {S S' S'' X Y Z : Type} {A B : Type*} {I : Sort*}

/-! ## Suprema -/

/-! ## Signals held -/

variable {V W : View S X} {s : S} {f : X → A} {g : X → B}

/-! ## Label changes and site changes -/

theorem comap_comap (V : View S X) (r : Y → X) (q : Z → Y) :
    (V.comap r).comap q = V.comap (r ∘ q) := rfl

/-! ## Products -/

/-! ## Centering -/

/-! ## Separation -/

end OAI.NumberTheory.ExtendedRiemannHypothesis.View

/-! ## Compatibility with layout operations -/
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_View_Pure
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.comap_encode _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.expand_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_layout
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Pure factors on views

A product of local factors is called pure. Adapts parts of
`OAI.NumberTheory.Transcendence.Tensor.Layout.Restrictions` to views.

Warning: a pure factor with integral values need not be pure over
the subring; the view may not have all combinations. Use purity over
the intended scalar type.
-/

section

open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View

variable {S S' X Y K : Type} {V : View S X} {W : View S Y}

/-! ## Extending a local function -/

/-- If a signal is held in a comap, extend it to a signal on the original view. -/
theorem Has.exists_extend {A : Type*} [Nonempty A] {s : S}
    {f : X → Y} {g : X → A} (h : (W.comap f).Has s g) :
    ∃ g' : Y → A, W.Has s g' ∧ ∀ x, g' (f x) = g x := by
  classical
  let e (y : Y) : Quotient (W.setoid s) := W.encode y s
  have he (y z : Y) : e y = e z ↔ W.rel s y z := W.rel_layout_encode ..
  let k (q : Quotient (W.setoid s)) : A :=
    if hq : ∃ x, e (f x) = q then g hq.choose else Classical.ofNonempty
  refine ⟨fun y => k (e y), fun _ _ h => congrArg k ((he ..).mpr h), ?_⟩
  intro x
  have hx : ∃ x', e (f x') = e (f x) := ⟨x, rfl⟩
  exact (dite_eq_left hx : k (e (f x)) = g hx.choose).trans (h ((he ..).mp hx.choose_spec))

/-! ## Closure operations -/

section Monoid
variable [CommMonoid K] {T U : X → K}

theorem Pure.exists_extend {f : X → Y} (h : (W.comap f).Pure T) :
    ∃ T', W.Pure T' ∧ ∀ x, T' (f x) = T x := by
  obtain ⟨s, c, g, hg, e⟩ := h
  obtain ⟨g', hg'⟩ := Classical.axiomOfChoice fun i => (hg i).exists_extend
  refine ⟨fun y => c * ∏ i ∈ s, g' i y, ⟨s, c, g', fun i => (hg' i).1, fun _ => rfl⟩, ?_⟩
  intro x
  simp only [e, fun i => (hg' i).2 x]

end Monoid

/-- Equality between quantities computable locally in each component. -/
theorem pure_eq [CommMonoidWithZero K] [DecidableEq Y] (hs : W.Separates)
    {f g : X → Y} (hf : W.comap f ≤ V) (hg : W.comap g ≤ V) :
    V.Pure (fun x => if f x = g x then (1 : K) else 0) := by
  classical
  let s := W.finite_supp.toFinset
  refine ⟨s, 1, fun i x => if W.rel i (f x) (g x) then 1 else 0, ?_, ?_⟩
  · intro i x y e
    have he : W.rel i (f x) (g x) ↔ W.rel i (f y) (g y) :=
      ⟨fun h => W.trans (W.symm (hf e)) (W.trans h (hg e)),
       fun h => W.trans (hf e) (W.trans h (W.symm (hg e)))⟩
    simp only [he]
  · intro x
    have he : (∀ i ∈ s, W.rel i (f x) (g x)) ↔ f x = g x := by
      constructor
      · intro h
        apply hs
        intro i
        by_cases hi : i ∈ W.supp
        · exact h i (by simpa [s])
        · exact W.rel_of_notMem hi _ _
      · intro h
        simp [h]
    simp only [one_mul, Finset.prod_boole, he]

end OAI.NumberTheory.ExtendedRiemannHypothesis.View
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_View_Push
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Pushforward and expansion identities
-/

section

open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View

variable {X Y Z X' Y' K : Type}

section
variable [AddCommMonoid K]

theorem push_apply_filter [Fintype X] [DecidableEq Y] (f : X → Y) (T : X → K) (y : Y) :
    push f T y = ∑ x with f x = y, T x := by
  rw [push, finsum_eq_sum_of_fintype]
  exact (Finset.sum_subtype _ (by simp) T).symm

theorem push_apply [Fintype X] [DecidableEq Y] (f : X → Y) (T : X → K) (y : Y) :
    push f T y = ∑ x, if f x = y then T x else 0 := by
  rw [push_apply_filter, Finset.sum_filter]

theorem push_injective (f : X → Y) (hf : Function.Injective f) (T : X → K) (x : X) :
    push f T (f x) = T x :=
  finsum_eq_single (fun z : {z // f z = f x} => T z) ⟨x, rfl⟩ fun z h => (h (Subtype.ext (hf z.2))).elim

@[simp]
theorem push_id (T : X → K) : push id T = T :=
  funext (push_injective id Function.injective_id T)

theorem push_equiv (e : X ≃ Y) (T : X → K) :
    push e T = T ∘ e.symm := by
  funext y
  obtain ⟨x, rfl⟩ := e.surjective y
  simp [push_injective e e.injective]

theorem push_push [Finite X] [Finite Y] (g : Y → Z) (f : X → Y) (T : X → K) :
    push g (push f T) = push (g ∘ f) T := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  funext z
  rw [push_apply_filter]
  simp_rw [push_apply]
  rw [Finset.sum_comm]
  simp

end

section
variable [CommSemiring K]

theorem sum_push_mul [Fintype X] [Fintype Y] (f : X → Y) (T : X → K) (g : Y → K) :
    ∑ y, push f T y * g y = ∑ x, T x * g (f x) := by
  classical
  simp_rw [push_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp

end


/-! ## Expansion -/

end OAI.NumberTheory.ExtendedRiemannHypothesis.View
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_View_Restrictions
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Restriction calculus on views

In particular the key principle: presenting a tensor via a comap
view is equivalent to pushing the coefficients forward via fiber
sums. Consequently instead of working on the canonical expansion,
one may use *any* expansion on a layout inducing the same local
relations, with the same push-forward recipe.

We work first at the level of restrictions with local kernels over a
specified subring. This is useful throughout, including to exhibit
algebraic degenerations over a field extension. Reindexings,
duplications etc. work over any subring, thus also give price
inequalities for any of our prices.
-/

section

namespace OAI.NumberTheory.Transcendence.Tensor.Layout

open OAI.NumberTheory.ExtendedRiemannHypothesis View

variable {S X Y Z K : Type} [CommRing K]

/-- Apply a kernel that may depend on the input summand, provided
it uses only the corresponding local information. -/
theorem ires_push_kernel [Fintype X] [Finite Y] [Finite Z]
    {R : Subring K} {L : Layout S Y} {M : Layout S Z} {f : X → Y}
    {T : X → K} {U : Z → K} {k : X × Z → R}
    (hk : ((L.view.comap f).prod M.view).Pure k)
    (h : ∀ z, U z = ∑ x, T x * k (x, z)) :
    L.IRes R (push f T) M U := by
  let := Fintype.ofFinite Y
  change ((L.prod M).view.comap (Prod.map f id)).Pure k at hk
  obtain ⟨k', hk', h'⟩ := hk.exists_extend
  refine ires_iff.mpr ⟨k', hk', fun z => ?_⟩
  rw [sum_push_mul, h]
  exact Finset.sum_congr rfl fun x _ => congrArg (fun c : R => T x * (c : K)) (h' (x, z)).symm

/-- Present a tensor on one layout or another. If the first layout
can locally decode the second, the second expansion is a local image. -/
theorem ires_push_push [Finite X] [Finite Y] [Finite Z]
    (R : Subring K) {L : Layout S Y} {M : Layout S Z} {f : X → Y} {g : X → Z}
    (T : X → K) (h : M.view.comap g ≤ L.view.comap f) :
    L.IRes R (push f T) M (push g T) := by
  classical
  let := Fintype.ofFinite X
  apply ires_push_kernel (k := fun p => if g p.1 = p.2 then 1 else 0)
  · exact View.pure_eq M.separates_view (fun _ _ _ k => h k.1) le_sup_right
  · intro z
    rw [push_apply]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : g x = z <;> simp [hx]

end OAI.NumberTheory.Transcendence.Tensor.Layout

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View

open OAI.NumberTheory.Transcendence.Tensor

variable {S X Y Z K : Type} [CommRing K]

section
variable [Finite X] [Finite Y] {R : Subring K} {V : View S X} {W : View S Y}

/-- Any realization restricts to the canonical one. -/
theorem ires_to_expand (R : Subring K) (T : X → K)
    (L : Layout S Y) (f : X → Y) (h : V ≤ L.view.comap f) :
    L.IRes R (push f T) V.layout (V.expand T) :=
  Layout.ires_push_push R T (by rwa [comap_encode])

theorem ires_of_expand (R : Subring K) (T : X → K)
    (L : Layout S Y) (f : X → Y) (h : L.view.comap f ≤ V) :
    V.layout.IRes R (V.expand T) L (push f T) :=
  Layout.ires_push_push R T (by rwa [comap_encode])

/-- Group terms according to an arbitrary function. -/
theorem ires_push (R : Subring K) (T : X → K) (f : X → Y) (h : W.comap f ≤ V) :
    V.IRes R T W (push f T) := by
  unfold IRes expand
  rw [push_push]
  exact ires_of_expand R T W.layout (W.encode ∘ f)
    (by rw [← comap_comap, comap_encode]; exact h)

theorem ires_of_push (R : Subring K) (T : X → K) (f : X → Y) (h : V ≤ W.comap f) :
    W.IRes R (push f T) V T := by
  unfold IRes expand
  rw [push_push]
  exact ires_to_expand R T W.layout (W.encode ∘ f)
    (by rw [← comap_comap, comap_encode]; exact h)

end

end OAI.NumberTheory.ExtendedRiemannHypothesis.View
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_View_API
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Pricing views

Restriction, reindexing, products, expansion, and basic values.

The restrictions here use kernels pure over a subring.
For a mixed classical/tensor system one may append outputs of a
pure kernel into layout-indexed labels; see `Price.cost_append`,
`Price.cost_kernel`. One may group arbitrarily many assignments
via a local function and add their coefficients; see
`Price.cost_push`. The case of perfect local coding in both
directions becomes simply `Price.cost_comap`. These operations
combine to avoid explicit manipulations with layouts and local
linear maps.

For converting to/from the bare `Price` API:
* Represent a layout-based tensor as a view: `Price.cost_view`.
* Represent a view on any layout via padding: `Price.cost_realize`.
* Collapse or change sites and pad at once: `Price.cost_map`.
* The latter also gives a fixed tensor to vary with site placement.

All apply directly to thermal or cold prices; many also work
for prices on abstract sites.
-/

section

open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable {S X Y Z K : Type} [Field K] {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}

namespace Price

open View

variable (p : Price W v)

/-! ## Basic reindexing -/

section
variable [Finite X] [Finite Y] {V : View S X} {V' : View S Y}

theorem cost_le_of_ires {R : Subring K} (hR : ∀ a ∈ R, v a ≤ 1)
    {T : X → K} {U : Y → K} (h : V.IRes R T V' U) :
    p.cost V' U ≤ p.cost V T :=
  p.val_le_of_ires hR h

theorem cost_push (T : X → K) (f : X → Y) (h : V'.comap f ≤ V) :
    p.cost V' (push f T) ≤ p.cost V T :=
  p.cost_le_of_ires p.toFlexPrice.integral_bot (ires_push _ T f h)

theorem cost_comap (V : View S Y) (f : X → Y) (T : X → K) :
    p.cost (V.comap f) T = p.cost V (push f T) :=
  le_antisymm
    (p.cost_le_of_ires p.toFlexPrice.integral_bot (ires_of_push _ T f le_rfl))
    (p.cost_push T f le_rfl)

theorem cost_equiv (e : X ≃ Y) (h : V'.comap e = V)
    {T : X → K} {U : Y → K} (hT : ∀ x, U (e x) = T x) :
    p.cost V T = p.cost V' U := by
  rw [← h, cost_comap, push_equiv]
  exact congrArg (p.cost V') (by simp [← funext hT, Function.comp_def])

end

/-! ## Realizations and placement -/

/-! ## Kernels -/

/-! ## Basic values -/

/-! ## Products -/

end Price
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Birth_Square
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Amalgamation of births

The pushout of two extensions has label space the pullback of the
label spaces. Such squares paste, are unique up to isomorphism (hence
determine the price), and exist subject to surjectivity. This proves

* `Nominal.of_exists`: any presentation of the contextual extension
  suffices to check the estimate
* `Born.trans`: composition adds errors
* `Born.push`: stability under extension.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Birth

open OAI.NumberTheory.Transcendence.Tensor Function

variable {S T U V : State} {b c ε δ : ℝ}

theorem Hom.ext {f g : Hom S T} (h : ∀ x, f x = g x) : f = g := by
  have := funext h
  cases f; cases g; cases this; rfl

theorem Hom.price_eq (f : Hom S T) (hf : Surjective f)
    (hr : ∀ ⦃s x y⦄, S.center.rel s (f x) (f y) → T.center.rel s x y)
    {K : Type} [Field K] (p : ColdPrice K) :
    p.center S.view = p.center T.view := by
  have hi : Injective f := by
    intro x y hxy
    have : T.center.rel 0 x y := hr (by rw [hxy])
    exact this.2 rfl
  let e := Equiv.ofBijective f ⟨hi, hf⟩
  have h : S.center.comap e = T.center := le_antisymm f.map (fun _ _ _ hxy => hr hxy)
  symm
  unfold Price.center
  rw [p.cost_equiv e h (T := 1) (U := 1) (fun _ => rfl)]

namespace Square

variable {f : Hom S T} {g : Hom S U} {h : Hom T V} {i : Hom U V}
variable {T' V' : State}

theorem flip (hs : Square f g h i) : Square g f i h where
  comm x := (hs.comm x).symm
  pair y x hyx := by
    obtain ⟨z, hz, hz'⟩ := hs.pair x y hyx.symm
    exact ⟨z, hz', hz⟩
  rel := fun h₁ h₂ => hs.rel h₂ h₁

theorem inj (hs : Square f g h i) {x y} (ht : h x = h y) (hu : i x = i y) :
    x = y := by
  have := hs.rel (s := 0) (x := x) (y := y) (by rw [ht]) (by rw [hu])
  exact this.2 rfl

theorem surj (hs : Square f g h i) (hf : Surjective f) : Surjective i := by
  intro y
  obtain ⟨x, hx⟩ := hf (g y)
  obtain ⟨z, -, hz⟩ := hs.pair x y hx
  exact ⟨z, hz⟩

theorem paste {f' : Hom T T'} {h' : Hom T' V'} {i' : Hom V V'}
    (hs : Square f g h i) (hs' : Square f' h h' i') :
    Square (f.trans f') g h' (i.trans i') where
  comm x := by rw [Hom.trans_apply, hs'.comm, hs.comm]; rfl
  pair x y hxy := by
    obtain ⟨z, hz, hz'⟩ := hs.pair (f' x) y hxy
    obtain ⟨w, hw, hw'⟩ := hs'.pair x z hz.symm
    exact ⟨w, hw, by rw [Hom.trans_apply, hw', hz']⟩
  rel h₁ h₂ := by
    refine hs'.rel h₁ (hs.rel ?_ h₂)
    rw [← hs'.comm, ← hs'.comm]
    exact f'.rel h₁

theorem id (f : Hom S T) : Square f (.id S) (.id T) f where
  comm _ := rfl
  pair x _ h := ⟨x, rfl, h⟩
  rel := fun ht _ => ht

theorem price_eq (hs : Square f g h i) {h' : Hom T V'} {i' : Hom U V'}
    (hs' : Square f g h' i') {K : Type} [Field K] (p : ColdPrice K) :
    p.center V.view = p.center V'.view := by
  choose φ hφ iφ using fun x => hs.pair _ _ (hs'.comm x)
  have hr (s) (x y) :
      V.center.rel s (φ x) (φ y) ↔ V'.center.rel s x y := by
    constructor
    · intro hxy
      exact hs'.rel (by rw [← hφ, ← hφ]; exact h.rel hxy)
        (by rw [← iφ, ← iφ]; exact i.rel hxy)
    · intro hxy
      exact hs.rel (by rw [hφ, hφ]; exact h'.rel hxy)
        (by rw [iφ, iφ]; exact i'.rel hxy)
  let e : Hom V V' := ⟨φ, fun _ _ _ => (hr ..).mpr⟩
  refine e.price_eq ?_ (fun _ _ _ => (hr ..).mp) p
  intro x
  obtain ⟨y, hy, hy'⟩ := hs'.pair _ _ (hs.comm x)
  exact ⟨y, hs.inj ((hφ y).trans hy) ((iφ y).trans hy')⟩

theorem exists_of_surjective (g : Hom S U) (hf : Surjective f) :
    ∃ (V : State) (h : Hom T V) (i : Hom U V), Square f g h i := by
  let E := {xy : T.E × U.E // f xy.1 = g xy.2}
  have : Nonempty E := by
    obtain ⟨y⟩ := U.nonempty
    obtain ⟨x, hx⟩ := hf (g y)
    exact ⟨⟨(x, y), hx⟩⟩
  let V := State.mk E (T.center.comap (fun x => x.val.1) ⊔ U.center.comap (fun x => x.val.2))
  let h : Hom T V := ⟨fun x => x.val.1, fun _ _ _ hxy => hxy.1.1⟩
  let i : Hom U V := ⟨fun x => x.val.2, fun _ _ _ hxy => hxy.1.2⟩
  refine ⟨V, h, i, fun x => x.property, fun x y hxy => ⟨⟨(x, y), hxy⟩, rfl, rfl⟩, ?_⟩
  intro s x y ht hu
  refine ⟨⟨ht, hu⟩, ?_⟩
  intro hs
  exact Subtype.ext (Prod.ext (ht.2 hs) (hu.2 hs))

end Square

variable {f : Hom S T}

/-- To prove the birth bound it suffices to exhibit a suitable
presentation of each contextual extension (amalgamation) and prove
the bound there. -/
theorem Nominal.of_exists (h : ∀ U (g : Hom S U),
    ∃ (V : State) (j : Hom T V) (i : Hom U V),
      Square f g j i ∧ ∀ ⦃K : Type⦄ [Field K] (p : ColdPrice K),
        p.center V.view - p.center U.view ∈ Set.Icc b (b + ε)) : Nominal f b ε := by
  intro U V g _ _ hs K _ p
  obtain ⟨_, _, _, hs', hp⟩ := h U g
  rw [hs.price_eq hs' p]
  exact hp p

theorem Born.refl (S : State) : Born (.id S) 0 := by
  refine ⟨fun x => ⟨x, rfl⟩, 0, Nominal.of_exists ?_⟩
  intro U g
  exact ⟨_, _, _, (Square.id g).flip, fun _ _ _ => by simp⟩

theorem Born.mono (h : Born f ε) (hε : ε ≤ δ) : Born f δ := by
  obtain ⟨hs, b, hb⟩ := h
  refine ⟨hs, b, ?_⟩
  intro _ _ _ _ _ sq _ _ p
  exact ⟨(hb sq p).1, (hb sq p).2.trans (by gcongr)⟩

theorem Born.trans {g : Hom T U} (hf : Born f ε) (hg : Born g δ) :
    Born (f.trans g) (ε + δ) := by
  obtain ⟨hf, b, hb⟩ := hf
  obtain ⟨hg, c, hc⟩ := hg
  refine ⟨hf.comp hg, b + c, Nominal.of_exists ?_⟩
  intro S' i
  obtain ⟨T', h, _, sq⟩ := Square.exists_of_surjective i hf
  obtain ⟨U', _, _, sq'⟩ := Square.exists_of_surjective h hg
  refine ⟨_, _, _, sq.paste sq', ?_⟩
  intro K _ p
  obtain ⟨lb, ub⟩ := hb sq p
  obtain ⟨lb', ub'⟩ := hc sq' p
  exact ⟨by linarith, by linarith⟩

variable {g : Hom S U} {h : Hom T V} {i : Hom U V}

theorem Nominal.push (hb : Nominal f b ε) (sq : Square f g h i) : Nominal i b ε := by
  intro _ _ _ _ _ sq'
  exact hb (sq.flip.paste sq'.flip).flip

theorem Born.push (hb : Born f ε) (sq : Square f g h i) : Born i ε := by
  obtain ⟨hs, b, hb⟩ := hb
  exact ⟨sq.surj hs, b, hb.push sq⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Birth
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Birth_Can
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Building sequences of births

Convenient proof rules for `Can`. With these rules one can reflect
the linear order of construction in a Lean proof.

A typical step is of the form

    refine h.bind δ ?_ ?_

where `h : Can S ε P`. We must check the budget for the whole
construction is at least ε + δ. Then

    intro T f x hx

gives a signal `x : T.E → A` and a guarantee

    hx : ∀ U g, P U (f.trans g) (x ∘ g)

(which may be tested at the identity); the remaining goal concerns
building in `T` with budget δ. Subsequent manipulations of the signal
in this or later states are by pure functions using `x` pulled back
along the appropriate projections.

Independent constructions can be put together with `Can.pi`.
-/

section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Birth

variable {S T : State} {A B : Type} {ε δ : ℝ}
variable {P : (T : State) → Hom S T → (T.E → A) → Prop}
variable {Q : (T : State) → Hom S T → (T.E → B) → Prop}

theorem Can.mono (h : Can S ε P) (hε : ε ≤ δ) : Can S δ P := by
  obtain ⟨T, f, hb, hx⟩ := h
  exact ⟨T, f, hb.mono hε, hx⟩

theorem Can.pure (x : S.E → A) (hε : 0 ≤ ε)
    (hx : ∀ T f, P T f (x ∘ f)) : Can S ε P :=
  ⟨S, .id S, (Born.refl S).mono hε, x, hx⟩

theorem Can.bind {budget : ℝ} (h : Can S ε P) (δ : ℝ) (hδ : ε + δ ≤ budget)
    (k : ∀ T (f : Hom S T) (x : T.E → A),
      (∀ U (g : Hom T U), P U (f.trans g) (x ∘ g)) →
      Can T δ (fun U g => Q U (f.trans g))) : Can S budget Q := by
  obtain ⟨T, f, hb, x, hx⟩ := h
  obtain ⟨U, g, hb', y, hy⟩ := k T f x hx
  exact ⟨U, f.trans g, (hb.trans hb').mono hδ, y, hy⟩

/-- Convenient binding with budget bookkeeping delayed by subtraction. -/
theorem Can.thenDo (h : Can S ε P)
    (k : ∀ T (f : Hom S T) (x : T.E → A),
      (∀ U (g : Hom T U), P U (f.trans g) (x ∘ g)) →
      Can T (δ - ε) (fun U g => Q U (f.trans g))) : Can S δ Q :=
  h.bind _ (by linarith) k

/-- Finish by a pure computation on the signal. This may depend
on the original labels too. -/
theorem Can.map (h : Can S ε P) (φ : S.E → A → B)
    (k : ∀ T f x, P T f x → Q T f (fun t => φ (f t) (x t))) :
    Can S ε Q := by
  refine h.thenDo ?_
  intro T f x hx
  exact .pure (fun t => φ (f t) (x t)) (by simp)
    fun U g => k U (f.trans g) (x ∘ g) (hx U g)

theorem Can.weaken {P' : (T : State) → Hom S T → (T.E → A) → Prop}
    (h : Can S ε P) (k : ∀ T f x, P T f x → P' T f x) :
    Can S ε P' :=
  h.map (fun _ x => x) k

/-- A construction can be postponed and used at a later state. -/
theorem Can.push (h : Can S ε P) (g : Hom S T) :
    Can T ε (fun U i => P U (g.trans i)) := by
  obtain ⟨U, f, hb, x, hx⟩ := h
  obtain ⟨V, j, i, sq⟩ := Square.exists_of_surjective g hb.surj
  have comm : f.trans j = g.trans i := Hom.ext sq.comm
  refine ⟨V, i, hb.push sq, x ∘ j, ?_⟩
  intro W k
  change P W ((g.trans i).trans k) _
  rw [← comm]
  exact hx W (j.trans k)

theorem Can.prod (h : Can S ε P) (k : Can S δ Q) :
    Can S (ε + δ) fun U f (z : U.E → A × B) =>
      P U f (fun t => (z t).1) ∧ Q U f (fun t => (z t).2) := by
  refine h.bind δ le_rfl ?_
  intro T f x hx
  refine (k.push f).map (fun t y => (x t, y)) ?_
  intro U g y hy
  exact ⟨hx U g, hy⟩

theorem Can.pi {ι : Type} [Fintype ι] {A : ι → Type} {ε : ι → ℝ}
    {P : (i : ι) → (T : State) → Hom S T → (T.E → A i) → Prop}
    (h : ∀ i, Can S (ε i) (P i)) :
    Can S (∑ i, ε i) fun T f (x : T.E → ∀ i, A i) =>
      ∀ i, P i T f (fun t => x t i) := by
  classical
  have : ∀ i, Nonempty (A i) := by
    intro i
    obtain ⟨T, _, _, x, _⟩ := h i
    exact T.nonempty.map x
  suffices h' : ∀ s : Finset ι, Can S (∑ i ∈ s, ε i) fun T f (x : T.E → ∀ i, A i) =>
      ∀ i ∈ s, P i T f (fun t => x t i) from
    (h' Finset.univ).weaken fun _ _ _ hx i => hx i (Finset.mem_univ i)
  intro s
  induction s using Finset.induction_on with
  | empty => exact .pure (fun _ i => Classical.choice (this i)) (by simp) (by simp)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    refine ((h i).prod ih).map (fun _ z => Function.update z.2 i z.1) ?_
    rintro T f x ⟨hx, hy⟩ j hj
    rcases Finset.mem_insert.mp hj with rfl | hjs
    · simpa using hx
    · simpa [Function.update_of_ne (ne_of_mem_of_not_mem hjs hi)] using hy j hjs

end OAI.NumberTheory.ExtendedRiemannHypothesis.Birth
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_CircuitOps
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.instFiniteSpace _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Holdings of pulse vectors
-/

section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

variable {q n : ℕ} {p : Params q} {E : Type} {V : View Plane E} {R : Type}
variable {U : Cell} {x y : Sig n E R}

variable [CommRing R]

theorem Held.lead {x : Sig n E (R × R)} (hx : Held V U x) :
    Held V U (lead x) :=
  hx.postcomp Prod.fst

theorem Held.full {x : Sig n E (R × R)} (hx : Held V U x) :
    Held V U (full x) :=
  hx.postcomp Prod.snd

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Scl_Rules
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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
local infix:70 " ⋆ₗ " => RealTerm.scale

-- The shape of the following lemmas is used by a light-weight rule parser.
section

theorem max_rules (x y : ℝ) :
    x ≤ max x y ∧ y ≤ max x y ∧
    (x ≤ y → max x y = y) ∧ (y ≤ x → max x y = x) :=
  ⟨le_max_left .., le_max_right .., max_eq_right, max_eq_left⟩

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

theorem log_two_false :
    69 ⋆ₗ 1 < 100 ⋆ₗ L false 2 ∧ 100 ⋆ₗ L false 2 < 70 ⋆ₗ 1 := by
  simp [RealTerm.scale, L_eq, den]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

section Natural
variable (m n : ℕ)

theorem nat_add : ((m + n : ℕ):ℝ) = m +ₗ n := Nat.cast_add ..
theorem nat_mul : ((m * n : ℕ):ℝ) = m * n := Nat.cast_mul ..

theorem nat_ceil (x : ℝ) :
    x ≤ (⌈x⌉₊ : ℝ) ∧ (⌈x⌉₊ : ℝ) < (max x 0) +ₗ 1 ∧
    (x ≤ 0 → (⌈x⌉₊ : ℝ) = 0) := by
  refine ⟨Nat.le_ceil _, ?_, fun h => by simp [Nat.ceil_eq_zero.mpr h]⟩
  rcases le_total x 0 with h|h
  · simp [Nat.ceil_eq_zero.mpr h, max_eq_right h, RealTerm.add]
  · rw [max_eq_left h]; exact Nat.ceil_lt_add_one h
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

noncomputable section
section
namespace OAI.NumberTheory.Transcendence.Arith.Scl.Asym
open Filter Asymptotics

universe u v w

variable (b : Bool) (t : ℝ) (n : ℕ)

theorem natEq (a b : ℕ) (h : a = b) : (a : ℝ) = b := by rw [h]

end OAI.NumberTheory.Transcendence.Arith.Scl.Asym
end
end

/-!
# Proof-producing linear solver interface

Compiles simplex oracle certificates into Lean proofs using Pack.
-/
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Scl_Generate
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Generating the log-linear diagram for `scl`

Given real comparisons, introduce LP variables for real expressions occurring
in them and for auxiliary expressions including logarithms. Add guarded
linear constraints (rules) by applying theorems about supported operations.

* `Gen.M`: builder monad. Intern real expressions as variables. Some light
  head normalization by *definitional* equality. Otherwise syntactic,
  except that definitional equality is also tried on apparent matches up to
  implicit/proof arguments.
* `lemmaAt`: apply rule theorem(s) based on the syntax. We assume standard
  instances, numerals etc. Proof checking up to Lean as usual.
* `visit`: emit rules based on the syntax, which can introduce more terms.
  E.g., a product will generally introduce logs — important for cancellation
  across inequalities with common factors. `close`: breadth-first expansion.
* Numerical coefficients: recognize some syntax trees as syntactically
  evaluating to rational numbers and shortcut this expansion (for speed
  and simplicity). In particular, multiplying by the coefficient gives
  a linear equation, recorded without conditions or auxiliary quantities.
  Preserve the log aspect too, with approximation of logs of constants.
* `deepen`: heuristically add more logs, increasing coverage where log
  cuts could help.
* `Monomial`: short AC product keys with proofs.
* `Expand`:
  * lift "rewrites" such as x = y + z (a rule on linear terms, possibly
    guarded) to products: from a product involving x add the corresponding
    products involving y and z, and a rule by distributivity. Don't go
    for full expansion; do some of it when it seems affordable.
  * create explicit "gap" terms (`gapsFor`), especially for asymptotics
    with exponents known strictly ordered. E.g., with a < b, this can
    help show that b log x beats a log x by a lot.
-/


/-!
# Distributivity

The diagram already supports scale-separated inequalities through
logs even without using distributivity explicitly. Here we target
tighter ones and exact cancellation, by lifting linear relations
to products. A particularly important case: the law of exponents
`L(x^(a+b)) = (a+b)*Lx = a*Lx + b*Lx`.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl.Monomial

section

namespace Proof

theorem left (x : ℝ) : 1 * x = x := one_mul x
theorem right (x : ℝ) : x * 1 = x := mul_one x
theorem single (x : ℝ) : x = x * 1 := (mul_one x).symm

theorem takeL (x a b c : ℝ) (h : a * b = c) : (x * a) * b = x * c := by rw [mul_assoc, h]
theorem takeR (x a b c : ℝ) (h : a * b = c) : a * (x * b) = x * c := by rw [mul_left_comm, h]
theorem merge (x y a b c : ℝ) (e : x = a) (f : y = b) (h : a * b = c) : x * y = c := by rw [e, f, h]
theorem join (x y z : ℝ) (e : x = z) (f : y = z) : x = y := e.trans f.symm

end Proof

end
end OAI.NumberTheory.Transcendence.Arith.Scl.Monomial
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Geometry_BinGeometry
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Geometry of the regular bins

* Bin count and width bounds.
* Open sector characterization.
* Negative and positive input bins.
-/

section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Set
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params

variable {q : ℕ} (p : Params q)

theorem card_bin : Fintype.card p.Bin = p.count + 3 := Fan.Bin.card

private theorem ec5220_1133_1_20 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B_ge q p

private theorem ec5220_1133_1_33 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), @Even Nat instAddNat n → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec5220_1133_1_14 q p) n)) (@LT.lt Real Real.instLT (ec5220_1133_1_14 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec5220_1133_1_14 q p) n)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec5220_1133_1_14 q p)

private theorem ec5220_1133_1_61 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_14 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec5220_1133_1_14 q p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_14 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec5220_1133_1_14 q p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec5220_1133_1_14 q p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_14 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_14 q p) → @LE.le Real Real.instLE (ec5220_1133_1_14 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec5220_1133_1_14 q p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec5220_1133_1_14 q p)

private theorem ec5220_1133_1_154 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 625) (nat_lit 4) (nat_lit 5) (@Eq.refl Bool Bool.true)

private theorem ec5220_1133_1_165 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec5220_1133_1_113), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec5220_1133_1_113 s ec5220_1133_1_113 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16) ec5220_1133_1_113

private theorem ec5220_1133_1_166 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212628) ec5220_1133_1_107) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 212628) ec5220_1133_1_107 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 212628) ec5220_1133_1_107 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 212628) ec5220_1133_1_107 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 212628) ec5220_1133_1_107 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 212628) ec5220_1133_1_107

private theorem ec5220_1133_1_171 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212628) ec5220_1133_1_107) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212628) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212628) ec5220_1133_1_107 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212628) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 212628) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212628) ec5220_1133_1_107 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 212628) ec5220_1133_1_107

private theorem ec5220_1133_1_182 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) ec5220_1133_1_105) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec5220_1133_1_105 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec5220_1133_1_105 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_105 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1956) ec5220_1133_1_105

private theorem ec5220_1133_1_186 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212628) ec5220_1133_1_107), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212628) ec5220_1133_1_107 s ec5220_1133_1_107 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 212628) ec5220_1133_1_107

private theorem ec5220_1133_1_190 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) ec5220_1133_1_105) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec5220_1133_1_105 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec5220_1133_1_105 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_105 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1956) ec5220_1133_1_105

private theorem ec5220_1133_1_191 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212628) ec5220_1133_1_107) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212628) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212628) ec5220_1133_1_107 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212628) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 212628) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 212628) ec5220_1133_1_107 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_107 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 212628) ec5220_1133_1_107

private theorem ec5220_1133_1_193 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec5220_1133_1_113) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec5220_1133_1_113 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec5220_1133_1_113 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_113 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16) ec5220_1133_1_113

private theorem ec5220_1133_1_194 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) ec5220_1133_1_105) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec5220_1133_1_105 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec5220_1133_1_105 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1956) ec5220_1133_1_105 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec5220_1133_1_105 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 1956) ec5220_1133_1_105

private theorem ec5220_1133_1_196 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec5220_1133_1_113) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec5220_1133_1_113 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec5220_1133_1_113 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16) ec5220_1133_1_113

private theorem ec5220_1133_1_200 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) ec5220_1133_1_105) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec5220_1133_1_105 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec5220_1133_1_105 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1956) ec5220_1133_1_105

private theorem ec5220_1133_1_202 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) ec5220_1133_1_105), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec5220_1133_1_105 s ec5220_1133_1_105 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1956) ec5220_1133_1_105

private theorem ec5220_1133_1_209 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212628) ec5220_1133_1_107) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212628) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212628) ec5220_1133_1_107 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212628) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 212628) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 212628) ec5220_1133_1_107 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_107 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 212628) ec5220_1133_1_107

private theorem ec5220_1133_1_219 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec5220_1133_1_113) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec5220_1133_1_113 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec5220_1133_1_113 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_113 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16) ec5220_1133_1_113

private theorem ec5220_1133_1_297 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec5220_1133_1_14 q p) ec5220_1133_1_39) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec5220_1133_1_33 q p ec5220_1133_1_39 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 65))).1

private theorem ec5220_1133_1_298 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10000) (nat_lit 4) (nat_lit 2) (nat_lit 625) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)

private theorem ec5220_1133_1_306 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)).1

private theorem ec5220_1133_1_345 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_14 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec5220_1133_1_14 q p) ec5220_1133_1_55)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_14 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec5220_1133_1_14 q p) ec5220_1133_1_55)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec5220_1133_1_14 q p) ec5220_1133_1_55)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec5220_1133_1_55 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_14 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_14 q p) → @LE.le Real Real.instLE (ec5220_1133_1_14 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec5220_1133_1_14 q p) ec5220_1133_1_55) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_61 q p ec5220_1133_1_55 (@Eq.refl Bool Bool.true)

private theorem ec5220_1133_1_349 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_14 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec5220_1133_1_14 q p) ec5220_1133_1_39)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec5220_1133_1_14 q p) ec5220_1133_1_39)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec5220_1133_1_39 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_14 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_14 q p) → @LE.le Real Real.instLE (ec5220_1133_1_14 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec5220_1133_1_14 q p) ec5220_1133_1_39) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec5220_1133_1_61 q p ec5220_1133_1_39 (@Eq.refl Bool Bool.true)).2

private theorem ec5220_1133_1_350 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_14 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec5220_1133_1_14 q p) ec5220_1133_1_55)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec5220_1133_1_14 q p) ec5220_1133_1_55)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec5220_1133_1_55 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_14 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_14 q p) → @LE.le Real Real.instLE (ec5220_1133_1_14 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec5220_1133_1_14 q p) ec5220_1133_1_55) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec5220_1133_1_345 q p).2

private theorem ec5220_1133_1_351 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_14 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec5220_1133_1_14 q p) ec5220_1133_1_44)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec5220_1133_1_14 q p) ec5220_1133_1_44)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec5220_1133_1_44 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_14 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_14 q p) → @LE.le Real Real.instLE (ec5220_1133_1_14 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec5220_1133_1_14 q p) ec5220_1133_1_44) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec5220_1133_1_61 q p ec5220_1133_1_44 (@Eq.refl Bool Bool.true)).2

private theorem ec5220_1133_1_355 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec5220_1133_1_14 q p) ec5220_1133_1_44)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec5220_1133_1_44 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_14 q p))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec5220_1133_1_351 q p).2.1

private theorem ec5220_1133_1_356 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec5220_1133_1_14 q p) ec5220_1133_1_39)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec5220_1133_1_39 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_14 q p))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec5220_1133_1_349 q p).2.1

private theorem ec5220_1133_1_357 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec5220_1133_1_14 q p) ec5220_1133_1_55)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec5220_1133_1_55 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_14 q p))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec5220_1133_1_350 q p).2.1

private theorem ec5220_1133_1_413 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (ec5220_1133_1_405 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_405 q p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_405 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec5220_1133_1_405 q p))) (And (@LT.lt Real Real.instLT (ec5220_1133_1_405 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec5220_1133_1_405 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_405 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec5220_1133_1_405 q p))) (@LE.le Real Real.instLE (ec5220_1133_1_405 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec5220_1133_1_405 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec5220_1133_1_405 q p)

private theorem ec5220_1133_1_418 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_405 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec5220_1133_1_405 q p))) (And (@LT.lt Real Real.instLT (ec5220_1133_1_405 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec5220_1133_1_405 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_405 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec5220_1133_1_405 q p))) (@LE.le Real Real.instLE (ec5220_1133_1_405 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec5220_1133_1_405 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec5220_1133_1_413 q p).2

private theorem ec5220_1133_1_419 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (ec5220_1133_1_405 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_405 q p))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec5220_1133_1_413 q p).1

private theorem ec5220_1133_1_429 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec5220_1133_1_135) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 3) ec5220_1133_1_69)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec5220_1133_1_135 ec5220_1133_1_69 Bool.false (nat_lit 3) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec5220_1133_1_50)

private theorem ec5220_1133_1_440 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (ec5220_1133_1_428 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_428 q p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_428 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec5220_1133_1_428 q p))) (And (@LT.lt Real Real.instLT (ec5220_1133_1_428 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec5220_1133_1_428 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_428 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec5220_1133_1_428 q p))) (@LE.le Real Real.instLE (ec5220_1133_1_428 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec5220_1133_1_428 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec5220_1133_1_428 q p)

private theorem ec5220_1133_1_447 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (ec5220_1133_1_428 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_428 q p))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec5220_1133_1_440 q p).1

private theorem ec5220_1133_1_448 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_428 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec5220_1133_1_428 q p))) (And (@LT.lt Real Real.instLT (ec5220_1133_1_428 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec5220_1133_1_428 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_428 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec5220_1133_1_428 q p))) (@LE.le Real Real.instLE (ec5220_1133_1_428 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec5220_1133_1_428 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec5220_1133_1_440 q p).2

private theorem ec5220_1133_1_460 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec5220_1133_1_451 q p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_451 q p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec5220_1133_1_451 q p)

private theorem ec5220_1133_1_480 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec5220_1133_1_397 ec5220_1133_1_58) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec5220_1133_1_58) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec5220_1133_1_58) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec5220_1133_1_397 ec5220_1133_1_58 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

private theorem ec5220_1133_1_494 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec5220_1133_1_68 ec5220_1133_1_431 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec5220_1133_1_68 ec5220_1133_1_431) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_68 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16) ec5220_1133_1_68 ec5220_1133_1_431

private theorem ec5220_1133_1_496 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec5220_1133_1_68 ec5220_1133_1_431 ec5220_1133_1_68 ec5220_1133_1_431 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16) ec5220_1133_1_68 ec5220_1133_1_431

private theorem ec5220_1133_1_499 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec5220_1133_1_68 ec5220_1133_1_431 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec5220_1133_1_68 ec5220_1133_1_431) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_68 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16) ec5220_1133_1_68 ec5220_1133_1_431

private theorem ec5220_1133_1_503 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec5220_1133_1_411) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec5220_1133_1_69)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec5220_1133_1_411 ec5220_1133_1_69 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo

private theorem ec5220_1133_1_531 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7312) ec5220_1133_1_117 ec5220_1133_1_500 ec5220_1133_1_117 ec5220_1133_1_500 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 7312) ec5220_1133_1_117 ec5220_1133_1_500

private theorem ec5220_1133_1_532 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7312) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7312) ec5220_1133_1_117 ec5220_1133_1_500 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7312) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7312) ec5220_1133_1_117 ec5220_1133_1_500 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 7312) ec5220_1133_1_117 ec5220_1133_1_500

private theorem ec5220_1133_1_533 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7312) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7312) ec5220_1133_1_117 ec5220_1133_1_500 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7312) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7312) ec5220_1133_1_117 ec5220_1133_1_500) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_117 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 7312) ec5220_1133_1_117 ec5220_1133_1_500

private theorem ec5220_1133_1_535 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7312) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7312) ec5220_1133_1_117 ec5220_1133_1_500 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7312) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7312) ec5220_1133_1_117 ec5220_1133_1_500) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_117 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 7312) ec5220_1133_1_117 ec5220_1133_1_500

private theorem ec5220_1133_1_537 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec5220_1133_1_536 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec5220_1133_1_536 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec5220_1133_1_536

private theorem ec5220_1133_1_541 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec5220_1133_1_536 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec5220_1133_1_536 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec5220_1133_1_536

private theorem ec5220_1133_1_543 :
    @LE.le Real Real.instLE ec5220_1133_1_135 ec5220_1133_1_131 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec5220_1133_1_135 ec5220_1133_1_131 ec5220_1133_1_429

private theorem ec5220_1133_1_544 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec5220_1133_1_536 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec5220_1133_1_536 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec5220_1133_1_536

private theorem ec5220_1133_1_555 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec5220_1133_1_399 (ec5220_1133_1_401 q p)) (ec5220_1133_1_401 q p) Bool.false (nat_lit 2) (nat_lit 1) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec5220_1133_1_399 (ec5220_1133_1_401 q p) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))

private theorem ec5220_1133_1_564 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec5220_1133_1_559 q p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_559 q p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec5220_1133_1_559 q p)

private theorem ec5220_1133_1_565 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_451 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_401 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_451 q p) (ec5220_1133_1_401 q p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_451 q p) → @LT.lt Real Real.instLT (ec5220_1133_1_401 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_451 q p) (ec5220_1133_1_401 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec5220_1133_1_451 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_401 q p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_451 q p) (ec5220_1133_1_401 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec5220_1133_1_451 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec5220_1133_1_401 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_451 q p) (ec5220_1133_1_401 q p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_451 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_401 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_451 q p) (ec5220_1133_1_401 q p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_451 q p) → @LE.le Real Real.instLE (ec5220_1133_1_401 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_451 q p) (ec5220_1133_1_401 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec5220_1133_1_451 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_401 q p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_451 q p) (ec5220_1133_1_401 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec5220_1133_1_451 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec5220_1133_1_401 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_451 q p) (ec5220_1133_1_401 q p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_451 q p) → @LE.le Real Real.instLE (ec5220_1133_1_451 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_451 q p) (ec5220_1133_1_401 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_401 q p) → @LE.le Real Real.instLE (ec5220_1133_1_401 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_451 q p) (ec5220_1133_1_401 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_451 q p) (ec5220_1133_1_401 q p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_451 q p) (ec5220_1133_1_401 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_451 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_401 q p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_451 q p) (ec5220_1133_1_401 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_451 q p) (ec5220_1133_1_401 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_451 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_401 q p)))))))))))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec5220_1133_1_451 q p) (ec5220_1133_1_401 q p)

private theorem ec5220_1133_1_573 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_451 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_401 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_451 q p) (ec5220_1133_1_401 q p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_451 q p) → @LE.le Real Real.instLE (ec5220_1133_1_401 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_451 q p) (ec5220_1133_1_401 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec5220_1133_1_451 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_401 q p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_451 q p) (ec5220_1133_1_401 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec5220_1133_1_451 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec5220_1133_1_401 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_451 q p) (ec5220_1133_1_401 q p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_451 q p) → @LE.le Real Real.instLE (ec5220_1133_1_451 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_451 q p) (ec5220_1133_1_401 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_401 q p) → @LE.le Real Real.instLE (ec5220_1133_1_401 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_451 q p) (ec5220_1133_1_401 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_451 q p) (ec5220_1133_1_401 q p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_451 q p) (ec5220_1133_1_401 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_451 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_401 q p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_451 q p) (ec5220_1133_1_401 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_451 q p) (ec5220_1133_1_401 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_451 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_401 q p)))))))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec5220_1133_1_565 q p).2.2.2.2

private theorem ec5220_1133_1_588 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2468) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2468) ec5220_1133_1_181 ec5220_1133_1_551 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2468) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2468) ec5220_1133_1_181 ec5220_1133_1_551) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_181 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2468) ec5220_1133_1_181 ec5220_1133_1_551

private theorem ec5220_1133_1_589 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2468) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2468) ec5220_1133_1_181 ec5220_1133_1_551 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2468) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2468) ec5220_1133_1_181 ec5220_1133_1_551 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2468) ec5220_1133_1_181 ec5220_1133_1_551

private theorem ec5220_1133_1_590 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2468) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2468) ec5220_1133_1_181 ec5220_1133_1_551 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2468) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2468) ec5220_1133_1_181 ec5220_1133_1_551) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_181 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2468) ec5220_1133_1_181 ec5220_1133_1_551

private theorem ec5220_1133_1_592 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2468) ec5220_1133_1_181 ec5220_1133_1_551 ec5220_1133_1_181 ec5220_1133_1_551 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2468) ec5220_1133_1_181 ec5220_1133_1_551

private theorem ec5220_1133_1_595 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec5220_1133_1_591 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec5220_1133_1_591 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec5220_1133_1_591

private theorem ec5220_1133_1_596 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec5220_1133_1_591 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec5220_1133_1_591 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec5220_1133_1_591 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec5220_1133_1_591

private theorem ec5220_1133_1_597 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec5220_1133_1_591 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec5220_1133_1_591 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec5220_1133_1_591

private theorem ec5220_1133_1_598 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec5220_1133_1_591 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec5220_1133_1_591 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec5220_1133_1_591

private theorem ec5220_1133_1_599 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec5220_1133_1_591 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec5220_1133_1_591 y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec5220_1133_1_591 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec5220_1133_1_591

private theorem ec5220_1133_1_604 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec5220_1133_1_95 ec5220_1133_1_566 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec5220_1133_1_95 ec5220_1133_1_566) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_95 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 5776) ec5220_1133_1_95 ec5220_1133_1_566

private theorem ec5220_1133_1_605 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec5220_1133_1_95 ec5220_1133_1_566 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec5220_1133_1_95 ec5220_1133_1_566 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 5776) ec5220_1133_1_95 ec5220_1133_1_566

private theorem ec5220_1133_1_606 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec5220_1133_1_95 ec5220_1133_1_566 ec5220_1133_1_95 ec5220_1133_1_566 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 5776) ec5220_1133_1_95 ec5220_1133_1_566

private theorem ec5220_1133_1_610 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec5220_1133_1_95 ec5220_1133_1_566 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec5220_1133_1_95 ec5220_1133_1_566) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_95 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 5776) ec5220_1133_1_95 ec5220_1133_1_566

private theorem ec5220_1133_1_611 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec5220_1133_1_600 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec5220_1133_1_600 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec5220_1133_1_600

private theorem ec5220_1133_1_612 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec5220_1133_1_600 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec5220_1133_1_600 y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec5220_1133_1_600 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec5220_1133_1_600

private theorem ec5220_1133_1_613 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec5220_1133_1_600 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec5220_1133_1_600 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec5220_1133_1_600

private theorem ec5220_1133_1_614 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 237768) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 237768) ec5220_1133_1_87 (ec5220_1133_1_574 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 237768) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 237768) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 237768) ec5220_1133_1_87 (ec5220_1133_1_574 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_87 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 237768) ec5220_1133_1_87 (ec5220_1133_1_574 q p)

private theorem ec5220_1133_1_615 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 696596) ec5220_1133_1_89 (ec5220_1133_1_571 q p) ec5220_1133_1_89 (ec5220_1133_1_571 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 696596) ec5220_1133_1_89 (ec5220_1133_1_571 q p)

private theorem ec5220_1133_1_616 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 457128) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 457128) ec5220_1133_1_119 (ec5220_1133_1_575 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 457128) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 457128) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 457128) ec5220_1133_1_119 (ec5220_1133_1_575 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_119 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 457128) ec5220_1133_1_119 (ec5220_1133_1_575 q p)

private theorem ec5220_1133_1_619 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 237768) ec5220_1133_1_87 (ec5220_1133_1_574 q p) ec5220_1133_1_87 (ec5220_1133_1_574 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 237768) ec5220_1133_1_87 (ec5220_1133_1_574 q p)

private theorem ec5220_1133_1_620 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 457128) ec5220_1133_1_119 (ec5220_1133_1_575 q p) ec5220_1133_1_119 (ec5220_1133_1_575 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 457128) ec5220_1133_1_119 (ec5220_1133_1_575 q p)

private theorem ec5220_1133_1_623 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec5220_1133_1_48 ec5220_1133_1_581 ec5220_1133_1_48 ec5220_1133_1_581 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40004) ec5220_1133_1_48 ec5220_1133_1_581

private theorem ec5220_1133_1_626 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec5220_1133_1_48 ec5220_1133_1_581 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec5220_1133_1_48 ec5220_1133_1_581) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_48 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40004) ec5220_1133_1_48 ec5220_1133_1_581

private theorem ec5220_1133_1_627 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 696596) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 696596) ec5220_1133_1_89 (ec5220_1133_1_571 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 696596) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 696596) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 696596) ec5220_1133_1_89 (ec5220_1133_1_571 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_89 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 696596) ec5220_1133_1_89 (ec5220_1133_1_571 q p)

private theorem ec5220_1133_1_628 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 457128) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 457128) ec5220_1133_1_119 (ec5220_1133_1_575 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 457128) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 457128) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 457128) ec5220_1133_1_119 (ec5220_1133_1_575 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_119 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 457128) ec5220_1133_1_119 (ec5220_1133_1_575 q p)

private theorem ec5220_1133_1_629 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec5220_1133_1_48 ec5220_1133_1_581 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec5220_1133_1_48 ec5220_1133_1_581) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_48 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40004) ec5220_1133_1_48 ec5220_1133_1_581

private theorem ec5220_1133_1_630 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 237768) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 237768) ec5220_1133_1_87 (ec5220_1133_1_574 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 237768) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 237768) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 237768) ec5220_1133_1_87 (ec5220_1133_1_574 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 237768) ec5220_1133_1_87 (ec5220_1133_1_574 q p)

private theorem ec5220_1133_1_632 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 237768) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 237768) ec5220_1133_1_87 (ec5220_1133_1_574 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 237768) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 237768) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 237768) ec5220_1133_1_87 (ec5220_1133_1_574 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_87 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 237768) ec5220_1133_1_87 (ec5220_1133_1_574 q p)

private theorem ec5220_1133_1_633 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 696596) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 696596) ec5220_1133_1_89 (ec5220_1133_1_571 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 696596) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 696596) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 696596) ec5220_1133_1_89 (ec5220_1133_1_571 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_89 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 696596) ec5220_1133_1_89 (ec5220_1133_1_571 q p)

private theorem ec5220_1133_1_636 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 696596) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 696596) ec5220_1133_1_89 (ec5220_1133_1_571 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 696596) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 696596) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 696596) ec5220_1133_1_89 (ec5220_1133_1_571 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 696596) ec5220_1133_1_89 (ec5220_1133_1_571 q p)

private theorem ec5220_1133_1_637 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 457128) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 457128) ec5220_1133_1_119 (ec5220_1133_1_575 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 457128) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 457128) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 457128) ec5220_1133_1_119 (ec5220_1133_1_575 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 457128) ec5220_1133_1_119 (ec5220_1133_1_575 q p)

private theorem ec5220_1133_1_638 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_625 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_625 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec5220_1133_1_625 q p)

private theorem ec5220_1133_1_639 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_624 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_624 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec5220_1133_1_624 q p)

private theorem ec5220_1133_1_640 :
    @LE.le Real Real.instLE ec5220_1133_1_69 ec5220_1133_1_411 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec5220_1133_1_411 ec5220_1133_1_69 ec5220_1133_1_503

private theorem ec5220_1133_1_641 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_625 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_625 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec5220_1133_1_625 q p)

private theorem ec5220_1133_1_642 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_625 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_625 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec5220_1133_1_625 q p)

private theorem ec5220_1133_1_643 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_617 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_617 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec5220_1133_1_617 q p)

private theorem ec5220_1133_1_644 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_624 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_624 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec5220_1133_1_624 q p)

private theorem ec5220_1133_1_645 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_617 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_617 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec5220_1133_1_617 q p)

private theorem ec5220_1133_1_646 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_624 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_624 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec5220_1133_1_624 q p)

private theorem ec5220_1133_1_647 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_617 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_617 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec5220_1133_1_617 q p)

private theorem ec5220_1133_1_650 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec5220_1133_1_428 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec5220_1133_1_448 q p).2.2.1 ((ec5220_1133_1_418 q p).2.2.1 (ec5220_1133_1_33 q p ec5220_1133_1_44 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 125))).1)

private theorem ec5220_1133_1_665 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec5220_1133_1_516) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec5220_1133_1_516 Bool.false (nat_lit 10000) (nat_lit 1) ec5220_1133_1_480

private theorem ec5220_1133_1_672 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec5220_1133_1_105 ec5220_1133_1_653 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec5220_1133_1_105 ec5220_1133_1_653 d t :=
  ec5220_1133_1_200 ec5220_1133_1_653

private theorem ec5220_1133_1_673 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42456055936) ec5220_1133_1_101 (ec5220_1133_1_656 q p) ec5220_1133_1_101 (ec5220_1133_1_656 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 42456055936) ec5220_1133_1_101 (ec5220_1133_1_656 q p)

private theorem ec5220_1133_1_674 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42456055936) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42456055936) ec5220_1133_1_101 (ec5220_1133_1_656 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42456055936) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42456055936) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 42456055936) ec5220_1133_1_101 (ec5220_1133_1_656 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_101 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 42456055936) ec5220_1133_1_101 (ec5220_1133_1_656 q p)

private theorem ec5220_1133_1_675 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42456055936) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42456055936) ec5220_1133_1_101 (ec5220_1133_1_656 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42456055936) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42456055936) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42456055936) ec5220_1133_1_101 (ec5220_1133_1_656 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 42456055936) ec5220_1133_1_101 (ec5220_1133_1_656 q p)

private theorem ec5220_1133_1_676 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42456055936) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42456055936) ec5220_1133_1_101 (ec5220_1133_1_656 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42456055936) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42456055936) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 42456055936) ec5220_1133_1_101 (ec5220_1133_1_656 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_101 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 42456055936) ec5220_1133_1_101 (ec5220_1133_1_656 q p)

private theorem ec5220_1133_1_677 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec5220_1133_1_105 ec5220_1133_1_653 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec5220_1133_1_105 ec5220_1133_1_653) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_105 d) :=
  ec5220_1133_1_182 ec5220_1133_1_653

private theorem ec5220_1133_1_678 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_559 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_451 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_559 q p) (ec5220_1133_1_451 q p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_559 q p) → @LT.lt Real Real.instLT (ec5220_1133_1_451 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_559 q p) (ec5220_1133_1_451 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec5220_1133_1_559 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_451 q p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_559 q p) (ec5220_1133_1_451 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec5220_1133_1_559 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec5220_1133_1_451 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_559 q p) (ec5220_1133_1_451 q p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_559 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_451 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_559 q p) (ec5220_1133_1_451 q p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_559 q p) → @LE.le Real Real.instLE (ec5220_1133_1_451 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_559 q p) (ec5220_1133_1_451 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec5220_1133_1_559 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_451 q p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_559 q p) (ec5220_1133_1_451 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec5220_1133_1_559 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec5220_1133_1_451 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_559 q p) (ec5220_1133_1_451 q p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_559 q p) → @LE.le Real Real.instLE (ec5220_1133_1_559 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_559 q p) (ec5220_1133_1_451 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_451 q p) → @LE.le Real Real.instLE (ec5220_1133_1_451 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_559 q p) (ec5220_1133_1_451 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_559 q p) (ec5220_1133_1_451 q p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_559 q p) (ec5220_1133_1_451 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_559 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_451 q p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_559 q p) (ec5220_1133_1_451 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_559 q p) (ec5220_1133_1_451 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_559 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_451 q p)))))))))))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec5220_1133_1_559 q p) (ec5220_1133_1_451 q p)

private theorem ec5220_1133_1_680 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec5220_1133_1_105 ec5220_1133_1_653 ec5220_1133_1_105 ec5220_1133_1_653 :=
  ec5220_1133_1_202 ec5220_1133_1_653

private theorem ec5220_1133_1_682 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec5220_1133_1_105 ec5220_1133_1_653 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec5220_1133_1_105 ec5220_1133_1_653) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_105 d) :=
  ec5220_1133_1_190 ec5220_1133_1_653

private theorem ec5220_1133_1_683 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec5220_1133_1_105 (ec5220_1133_1_657 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec5220_1133_1_105 (ec5220_1133_1_657 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_105 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_190 (ec5220_1133_1_657 q p)

private theorem ec5220_1133_1_686 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_679 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_679 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec5220_1133_1_679 q p)

private theorem ec5220_1133_1_687 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec5220_1133_1_105 (ec5220_1133_1_657 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec5220_1133_1_105 (ec5220_1133_1_657 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_105 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_182 (ec5220_1133_1_657 q p)

private theorem ec5220_1133_1_688 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_679 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_679 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec5220_1133_1_679 q p)

private theorem ec5220_1133_1_689 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec5220_1133_1_681 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec5220_1133_1_681 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec5220_1133_1_681

private theorem ec5220_1133_1_690 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec5220_1133_1_105 (ec5220_1133_1_657 q p) ec5220_1133_1_105 (ec5220_1133_1_657 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_202 (ec5220_1133_1_657 q p)

private theorem ec5220_1133_1_691 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec5220_1133_1_105 (ec5220_1133_1_657 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec5220_1133_1_105 (ec5220_1133_1_657 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_200 (ec5220_1133_1_657 q p)

private theorem ec5220_1133_1_692 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_679 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_679 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec5220_1133_1_679 q p)

private theorem ec5220_1133_1_693 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec5220_1133_1_681 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec5220_1133_1_681 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec5220_1133_1_681

private theorem ec5220_1133_1_695 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_685 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_685 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec5220_1133_1_685 q p)

private theorem ec5220_1133_1_696 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_559 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_451 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_559 q p) (ec5220_1133_1_451 q p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_559 q p) → @LE.le Real Real.instLE (ec5220_1133_1_451 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_559 q p) (ec5220_1133_1_451 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec5220_1133_1_559 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_451 q p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_559 q p) (ec5220_1133_1_451 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec5220_1133_1_559 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec5220_1133_1_451 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_559 q p) (ec5220_1133_1_451 q p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_559 q p) → @LE.le Real Real.instLE (ec5220_1133_1_559 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_559 q p) (ec5220_1133_1_451 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_451 q p) → @LE.le Real Real.instLE (ec5220_1133_1_451 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_559 q p) (ec5220_1133_1_451 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_559 q p) (ec5220_1133_1_451 q p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_559 q p) (ec5220_1133_1_451 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_559 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_451 q p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_559 q p) (ec5220_1133_1_451 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_559 q p) (ec5220_1133_1_451 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_559 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_451 q p)))))))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec5220_1133_1_678 q p).2.2.2.2

private theorem ec5220_1133_1_698 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_685 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_685 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec5220_1133_1_685 q p)

private theorem ec5220_1133_1_699 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_685 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_685 q p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_685 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec5220_1133_1_685 q p)

private theorem ec5220_1133_1_702 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212628) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212628) ec5220_1133_1_107 (ec5220_1133_1_664 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212628) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 212628) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 212628) ec5220_1133_1_107 (ec5220_1133_1_664 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_107 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_209 (ec5220_1133_1_664 q p)

private theorem ec5220_1133_1_703 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212628) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212628) ec5220_1133_1_107 (ec5220_1133_1_664 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212628) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 212628) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212628) ec5220_1133_1_107 (ec5220_1133_1_664 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_171 (ec5220_1133_1_664 q p)

private theorem ec5220_1133_1_704 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212628) ec5220_1133_1_107 (ec5220_1133_1_664 q p) ec5220_1133_1_107 (ec5220_1133_1_664 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_186 (ec5220_1133_1_664 q p)

private theorem ec5220_1133_1_705 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212628) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212628) ec5220_1133_1_107 (ec5220_1133_1_664 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212628) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 212628) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 212628) ec5220_1133_1_107 (ec5220_1133_1_664 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_107 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_191 (ec5220_1133_1_664 q p)

private theorem ec5220_1133_1_707 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LE.le Real Real.instLE (ec5220_1133_1_700 q p) (@Nat.cast Real Real.instNatCast (@Nat.ceil Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring Real Real.instRing Real.linearOrder Real.instFloorRing) (ec5220_1133_1_700 q p)))) (And (@LT.lt Real Real.instLT (@Nat.cast Real Real.instNatCast (@Nat.ceil Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring Real Real.instRing Real.linearOrder Real.instFloorRing) (ec5220_1133_1_700 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Max.max Real Real.instMax (ec5220_1133_1_700 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (@LE.le Real Real.instLE (ec5220_1133_1_700 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@Nat.cast Real Real.instNatCast (@Nat.ceil Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring Real Real.instRing Real.linearOrder Real.instFloorRing) (ec5220_1133_1_700 q p))) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_ceil (ec5220_1133_1_700 q p)

private theorem ec5220_1133_1_708 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_701 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_701 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec5220_1133_1_701 q p)

private theorem ec5220_1133_1_710 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec5220_1133_1_52 (ec5220_1133_1_694 q p) ec5220_1133_1_52 (ec5220_1133_1_694 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec5220_1133_1_52 (ec5220_1133_1_694 q p)

private theorem ec5220_1133_1_713 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec5220_1133_1_52 (ec5220_1133_1_694 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec5220_1133_1_52 (ec5220_1133_1_694 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_52 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec5220_1133_1_52 (ec5220_1133_1_694 q p)

private theorem ec5220_1133_1_714 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec5220_1133_1_52 (ec5220_1133_1_694 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec5220_1133_1_52 (ec5220_1133_1_694 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_52 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec5220_1133_1_52 (ec5220_1133_1_694 q p)

private theorem ec5220_1133_1_715 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec5220_1133_1_68 ec5220_1133_1_431 ec5220_1133_1_8 ec5220_1133_1_236 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16) ec5220_1133_1_68 ec5220_1133_1_431 ec5220_1133_1_8 ec5220_1133_1_135 ec5220_1133_1_236 ec5220_1133_1_496

private theorem ec5220_1133_1_716 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_712 q p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec5220_1133_1_712 q p)

private theorem ec5220_1133_1_717 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_712 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec5220_1133_1_712 q p)

private theorem ec5220_1133_1_720 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212628) ec5220_1133_1_107 (ec5220_1133_1_697 q p) ec5220_1133_1_107 (ec5220_1133_1_697 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_186 (ec5220_1133_1_697 q p)

private theorem ec5220_1133_1_721 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212628) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212628) ec5220_1133_1_107 (ec5220_1133_1_697 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212628) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 212628) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 212628) ec5220_1133_1_107 (ec5220_1133_1_697 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_107 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_191 (ec5220_1133_1_697 q p)

private theorem ec5220_1133_1_722 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212628) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212628) ec5220_1133_1_107 (ec5220_1133_1_697 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212628) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 212628) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 212628) ec5220_1133_1_107 (ec5220_1133_1_697 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_107 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_209 (ec5220_1133_1_697 q p)

private theorem ec5220_1133_1_723 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212628) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212628) ec5220_1133_1_107 (ec5220_1133_1_697 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212628) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 212628) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212628) ec5220_1133_1_107 (ec5220_1133_1_697 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_171 (ec5220_1133_1_697 q p)

private theorem ec5220_1133_1_724 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_719 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_719 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec5220_1133_1_719 q p)

private theorem ec5220_1133_1_729 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (c : Real), @LT.lt Real Real.instLT ec5220_1133_1_142 (ec5220_1133_1_706 q p) → @LE.le Real Real.instLE (ec5220_1133_1_706 q p) c → @LT.lt Real Real.instLT ec5220_1133_1_142 c :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW ec5220_1133_1_142 (ec5220_1133_1_706 q p)

private theorem ec5220_1133_1_731 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_679 q p) ec5220_1133_1_69 ec5220_1133_1_185 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_679 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec5220_1133_1_69) (Nat.mul n ec5220_1133_1_185) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_688 q p ec5220_1133_1_69 ec5220_1133_1_185

private theorem ec5220_1133_1_736 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (@Nat.cast Real Real.instNatCast (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (ec5220_1133_1_728 q p) ec5220_1133_1_50)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast (ec5220_1133_1_728 q p)) (@Nat.cast Real Real.instNatCast ec5220_1133_1_50)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add (ec5220_1133_1_728 q p) ec5220_1133_1_50

private theorem ec5220_1133_1_739 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_712 q p) ec5220_1133_1_294 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_712 q p) (Nat.mul (Nat.succ n) ec5220_1133_1_294) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec5220_1133_1_712 q p) ec5220_1133_1_294

private theorem ec5220_1133_1_752 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7312) ec5220_1133_1_117 ec5220_1133_1_500 ec5220_1133_1_56 ec5220_1133_1_402 :=
  ec5220_1133_1_532 ec5220_1133_1_56 ec5220_1133_1_37 ec5220_1133_1_402 ec5220_1133_1_531

private theorem ec5220_1133_1_753 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2637627396) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2637627396) ec5220_1133_1_66 (ec5220_1133_1_743 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2637627396) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2637627396) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2637627396) ec5220_1133_1_66 (ec5220_1133_1_743 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_66 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2637627396) ec5220_1133_1_66 (ec5220_1133_1_743 q p)

private theorem ec5220_1133_1_755 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2637627396) ec5220_1133_1_66 (ec5220_1133_1_743 q p) ec5220_1133_1_66 (ec5220_1133_1_743 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2637627396) ec5220_1133_1_66 (ec5220_1133_1_743 q p)

private theorem ec5220_1133_1_756 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2637627396) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2637627396) ec5220_1133_1_66 (ec5220_1133_1_743 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2637627396) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2637627396) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2637627396) ec5220_1133_1_66 (ec5220_1133_1_743 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_66 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2637627396) ec5220_1133_1_66 (ec5220_1133_1_743 q p)

private theorem ec5220_1133_1_759 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_754 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_754 q p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_754 q p) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec5220_1133_1_754 q p)

private theorem ec5220_1133_1_761 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1322295288) ec5220_1133_1_42 (ec5220_1133_1_748 q p) ec5220_1133_1_42 (ec5220_1133_1_748 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1322295288) ec5220_1133_1_42 (ec5220_1133_1_748 q p)

private theorem ec5220_1133_1_762 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1322295288) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1322295288) ec5220_1133_1_42 (ec5220_1133_1_748 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1322295288) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1322295288) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1322295288) ec5220_1133_1_42 (ec5220_1133_1_748 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_42 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1322295288) ec5220_1133_1_42 (ec5220_1133_1_748 q p)

private theorem ec5220_1133_1_764 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1322295288) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1322295288) ec5220_1133_1_42 (ec5220_1133_1_748 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1322295288) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1322295288) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1322295288) ec5220_1133_1_42 (ec5220_1133_1_748 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_42 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1322295288) ec5220_1133_1_42 (ec5220_1133_1_748 q p)

private theorem ec5220_1133_1_768 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_763 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_763 q p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_763 q p) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec5220_1133_1_763 q p)

private theorem ec5220_1133_1_769 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec5220_1133_1_559 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 2) (ec5220_1133_1_401 q p))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec5220_1133_1_559 q p) (ec5220_1133_1_401 q p) Bool.false (nat_lit 2) (nat_lit 0) (ec5220_1133_1_555 q p)

private theorem ec5220_1133_1_771 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_712 q p) ec5220_1133_1_354 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_712 q p) ec5220_1133_1_393 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_712 q p) (Nat.add ec5220_1133_1_354 ec5220_1133_1_393) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec5220_1133_1_712 q p) ec5220_1133_1_354 ec5220_1133_1_393

private theorem ec5220_1133_1_784 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2637627400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2637627400) ec5220_1133_1_112 (ec5220_1133_1_774 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2637627400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2637627400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2637627400) ec5220_1133_1_112 (ec5220_1133_1_774 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_112 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2637627400) ec5220_1133_1_112 (ec5220_1133_1_774 q p)

private theorem ec5220_1133_1_785 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2637627400) ec5220_1133_1_112 (ec5220_1133_1_774 q p) ec5220_1133_1_112 (ec5220_1133_1_774 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2637627400) ec5220_1133_1_112 (ec5220_1133_1_774 q p)

private theorem ec5220_1133_1_786 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2637627400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2637627400) ec5220_1133_1_112 (ec5220_1133_1_774 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2637627400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2637627400) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2637627400) ec5220_1133_1_112 (ec5220_1133_1_774 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2637627400) ec5220_1133_1_112 (ec5220_1133_1_774 q p)

private theorem ec5220_1133_1_787 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2637627400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2637627400) ec5220_1133_1_112 (ec5220_1133_1_774 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2637627400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2637627400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2637627400) ec5220_1133_1_112 (ec5220_1133_1_774 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_112 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2637627400) ec5220_1133_1_112 (ec5220_1133_1_774 q p)

private theorem ec5220_1133_1_789 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_788 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_788 q p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_788 q p) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec5220_1133_1_788 q p)

private theorem ec5220_1133_1_790 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_788 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_788 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_788 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec5220_1133_1_788 q p)

private theorem ec5220_1133_1_801 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10586161184) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10586161184) ec5220_1133_1_99 (ec5220_1133_1_791 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10586161184) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10586161184) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10586161184) ec5220_1133_1_99 (ec5220_1133_1_791 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_99 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 10586161184) ec5220_1133_1_99 (ec5220_1133_1_791 q p)

private theorem ec5220_1133_1_802 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10586161184) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10586161184) ec5220_1133_1_99 (ec5220_1133_1_791 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10586161184) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10586161184) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10586161184) ec5220_1133_1_99 (ec5220_1133_1_791 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_99 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 10586161184) ec5220_1133_1_99 (ec5220_1133_1_791 q p)

private theorem ec5220_1133_1_803 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10586161184) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10586161184) ec5220_1133_1_99 (ec5220_1133_1_791 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10586161184) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10586161184) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10586161184) ec5220_1133_1_99 (ec5220_1133_1_791 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 10586161184) ec5220_1133_1_99 (ec5220_1133_1_791 q p)

private theorem ec5220_1133_1_806 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10586161184) ec5220_1133_1_99 (ec5220_1133_1_791 q p) ec5220_1133_1_99 (ec5220_1133_1_791 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 10586161184) ec5220_1133_1_99 (ec5220_1133_1_791 q p)

private theorem ec5220_1133_1_807 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_804 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_804 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec5220_1133_1_804 q p)

private theorem ec5220_1133_1_808 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_804 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_804 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec5220_1133_1_804 q p)

private theorem ec5220_1133_1_809 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_804 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_804 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec5220_1133_1_804 q p)

private theorem ec5220_1133_1_813 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5171072) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5171072) ec5220_1133_1_187 (ec5220_1133_1_799 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5171072) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5171072) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5171072) ec5220_1133_1_187 (ec5220_1133_1_799 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 5171072) ec5220_1133_1_187 (ec5220_1133_1_799 q p)

private theorem ec5220_1133_1_814 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5171072) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5171072) ec5220_1133_1_187 (ec5220_1133_1_799 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5171072) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5171072) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5171072) ec5220_1133_1_187 (ec5220_1133_1_799 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_187 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 5171072) ec5220_1133_1_187 (ec5220_1133_1_799 q p)

private theorem ec5220_1133_1_815 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5171072) ec5220_1133_1_187 (ec5220_1133_1_799 q p) ec5220_1133_1_187 (ec5220_1133_1_799 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 5171072) ec5220_1133_1_187 (ec5220_1133_1_799 q p)

private theorem ec5220_1133_1_816 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5171072) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5171072) ec5220_1133_1_187 (ec5220_1133_1_799 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5171072) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5171072) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5171072) ec5220_1133_1_187 (ec5220_1133_1_799 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_187 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 5171072) ec5220_1133_1_187 (ec5220_1133_1_799 q p)

private theorem ec5220_1133_1_817 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_811 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_811 q p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_811 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec5220_1133_1_811 q p)

private theorem ec5220_1133_1_818 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_811 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_811 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_811 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec5220_1133_1_811 q p)

private theorem ec5220_1133_1_819 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_811 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_811 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec5220_1133_1_811 q p)

private theorem ec5220_1133_1_820 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_811 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_811 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec5220_1133_1_811 q p)

private theorem ec5220_1133_1_821 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_811 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_811 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec5220_1133_1_811 q p)

private theorem ec5220_1133_1_822 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2468) ec5220_1133_1_181 ec5220_1133_1_551 ec5220_1133_1_91 ec5220_1133_1_501 :=
  ec5220_1133_1_589 ec5220_1133_1_91 ec5220_1133_1_35 ec5220_1133_1_501 ec5220_1133_1_592

private theorem ec5220_1133_1_824 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_804 q p) ec5220_1133_1_69 ec5220_1133_1_170 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_804 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec5220_1133_1_69) (Nat.mul n ec5220_1133_1_170) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_809 q p ec5220_1133_1_69 ec5220_1133_1_170

private theorem ec5220_1133_1_825 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec5220_1133_1_95 ec5220_1133_1_566 ec5220_1133_1_62 ec5220_1133_1_517 :=
  ec5220_1133_1_605 ec5220_1133_1_62 ec5220_1133_1_37 ec5220_1133_1_517 ec5220_1133_1_606

private theorem ec5220_1133_1_826 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2637627404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2637627404) ec5220_1133_1_120 (ec5220_1133_1_823 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2637627404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2637627404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2637627404) ec5220_1133_1_120 (ec5220_1133_1_823 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_120 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2637627404) ec5220_1133_1_120 (ec5220_1133_1_823 q p)

private theorem ec5220_1133_1_827 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2637627404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2637627404) ec5220_1133_1_120 (ec5220_1133_1_823 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2637627404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2637627404) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2637627404) ec5220_1133_1_120 (ec5220_1133_1_823 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2637627404) ec5220_1133_1_120 (ec5220_1133_1_823 q p)

private theorem ec5220_1133_1_828 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2637627404) ec5220_1133_1_120 (ec5220_1133_1_823 q p) ec5220_1133_1_120 (ec5220_1133_1_823 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2637627404) ec5220_1133_1_120 (ec5220_1133_1_823 q p)

private theorem ec5220_1133_1_830 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2637627404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2637627404) ec5220_1133_1_120 (ec5220_1133_1_823 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2637627404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2637627404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2637627404) ec5220_1133_1_120 (ec5220_1133_1_823 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_120 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2637627404) ec5220_1133_1_120 (ec5220_1133_1_823 q p)

private theorem ec5220_1133_1_831 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_829 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_829 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec5220_1133_1_829 q p)

private theorem ec5220_1133_1_832 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_811 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec5220_1133_1_69) ec5220_1133_1_247 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_811 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec5220_1133_1_69)) (Nat.mul n ec5220_1133_1_247) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_820 q p ec5220_1133_1_69 ec5220_1133_1_247

private theorem ec5220_1133_1_833 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 696596) ec5220_1133_1_89 (ec5220_1133_1_571 q p) ec5220_1133_1_67 (ec5220_1133_1_523 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_636 q p ec5220_1133_1_67 (ec5220_1133_1_41 q p) (ec5220_1133_1_523 q p) (ec5220_1133_1_615 q p)

private theorem ec5220_1133_1_834 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 237768) ec5220_1133_1_87 (ec5220_1133_1_574 q p) ec5220_1133_1_47 (ec5220_1133_1_525 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_630 q p ec5220_1133_1_47 (ec5220_1133_1_41 q p) (ec5220_1133_1_525 q p) (ec5220_1133_1_619 q p)

private theorem ec5220_1133_1_835 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 457128) ec5220_1133_1_119 (ec5220_1133_1_575 q p) ec5220_1133_1_49 (ec5220_1133_1_521 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_637 q p ec5220_1133_1_49 (ec5220_1133_1_41 q p) (ec5220_1133_1_521 q p) (ec5220_1133_1_620 q p)

private theorem ec5220_1133_1_836 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7312) ec5220_1133_1_117 ec5220_1133_1_500 ec5220_1133_1_4 ec5220_1133_1_270 :=
  ec5220_1133_1_532 ec5220_1133_1_4 ec5220_1133_1_35 ec5220_1133_1_270 ec5220_1133_1_752

private theorem ec5220_1133_1_837 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec5220_1133_1_48 ec5220_1133_1_581 ec5220_1133_1_18 ec5220_1133_1_275 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40004) ec5220_1133_1_48 ec5220_1133_1_581 ec5220_1133_1_18 ec5220_1133_1_516 ec5220_1133_1_275 ec5220_1133_1_623

private theorem ec5220_1133_1_850 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec5220_1133_1_113 (ec5220_1133_1_844 q p) ec5220_1133_1_113 (ec5220_1133_1_844 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_165 (ec5220_1133_1_844 q p)

private theorem ec5220_1133_1_851 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec5220_1133_1_113 (ec5220_1133_1_844 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec5220_1133_1_113 (ec5220_1133_1_844 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_113 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_219 (ec5220_1133_1_844 q p)

private theorem ec5220_1133_1_852 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec5220_1133_1_113 (ec5220_1133_1_844 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec5220_1133_1_113 (ec5220_1133_1_844 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_113 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_193 (ec5220_1133_1_844 q p)

private theorem ec5220_1133_1_853 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec5220_1133_1_113 (ec5220_1133_1_844 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec5220_1133_1_113 (ec5220_1133_1_844 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_196 (ec5220_1133_1_844 q p)

private theorem ec5220_1133_1_854 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec5220_1133_1_105 ec5220_1133_1_653 ec5220_1133_1_51 ec5220_1133_1_406 :=
  ec5220_1133_1_672 ec5220_1133_1_51 ec5220_1133_1_520 ec5220_1133_1_406 ec5220_1133_1_680

private theorem ec5220_1133_1_855 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42456055936) ec5220_1133_1_101 (ec5220_1133_1_656 q p) ec5220_1133_1_45 (ec5220_1133_1_515 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_675 q p ec5220_1133_1_45 (ec5220_1133_1_416 q p) (ec5220_1133_1_515 q p) (ec5220_1133_1_673 q p)

private theorem ec5220_1133_1_856 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec5220_1133_1_105 (ec5220_1133_1_657 q p) ec5220_1133_1_51 (ec5220_1133_1_412 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_691 q p ec5220_1133_1_51 ec5220_1133_1_520 (ec5220_1133_1_412 q p) (ec5220_1133_1_690 q p)

private theorem ec5220_1133_1_860 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec5220_1133_1_113 (ec5220_1133_1_859 q p) ec5220_1133_1_113 (ec5220_1133_1_859 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_165 (ec5220_1133_1_859 q p)

private theorem ec5220_1133_1_861 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec5220_1133_1_113 (ec5220_1133_1_859 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec5220_1133_1_113 (ec5220_1133_1_859 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_113 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_193 (ec5220_1133_1_859 q p)

private theorem ec5220_1133_1_862 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec5220_1133_1_93 (ec5220_1133_1_858 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec5220_1133_1_93 (ec5220_1133_1_858 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec5220_1133_1_93 (ec5220_1133_1_858 q p)

private theorem ec5220_1133_1_863 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec5220_1133_1_93 (ec5220_1133_1_858 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec5220_1133_1_93 (ec5220_1133_1_858 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_93 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec5220_1133_1_93 (ec5220_1133_1_858 q p)

private theorem ec5220_1133_1_864 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec5220_1133_1_93 (ec5220_1133_1_858 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec5220_1133_1_93 (ec5220_1133_1_858 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_93 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec5220_1133_1_93 (ec5220_1133_1_858 q p)

private theorem ec5220_1133_1_866 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec5220_1133_1_113 (ec5220_1133_1_859 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec5220_1133_1_113 (ec5220_1133_1_859 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_196 (ec5220_1133_1_859 q p)

private theorem ec5220_1133_1_868 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212628) ec5220_1133_1_107 (ec5220_1133_1_664 q p) ec5220_1133_1_54 (ec5220_1133_1_542 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_703 q p ec5220_1133_1_54 (ec5220_1133_1_415 q p) (ec5220_1133_1_542 q p) (ec5220_1133_1_704 q p)

private theorem ec5220_1133_1_869 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec5220_1133_1_113 (ec5220_1133_1_859 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec5220_1133_1_113 (ec5220_1133_1_859 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_113 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_219 (ec5220_1133_1_859 q p)

private theorem ec5220_1133_1_870 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec5220_1133_1_93 (ec5220_1133_1_858 q p) ec5220_1133_1_93 (ec5220_1133_1_858 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec5220_1133_1_93 (ec5220_1133_1_858 q p)

private theorem ec5220_1133_1_871 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_865 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec5220_1133_1_865 q p)

private theorem ec5220_1133_1_872 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_865 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_865 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_865 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec5220_1133_1_865 q p)

private theorem ec5220_1133_1_874 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2468) ec5220_1133_1_181 ec5220_1133_1_551 ec5220_1133_1_46 ec5220_1133_1_403 :=
  ec5220_1133_1_589 ec5220_1133_1_46 ec5220_1133_1_36 ec5220_1133_1_403 ec5220_1133_1_822

private theorem ec5220_1133_1_876 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec5220_1133_1_52 (ec5220_1133_1_694 q p)) (ec5220_1133_1_401 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_52 ec5220_1133_1_24) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_714 q p ec5220_1133_1_24 (ec5220_1133_1_401 q p) (ec5220_1133_1_579 q p) (ec5220_1133_1_710 q p)

private theorem ec5220_1133_1_877 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec5220_1133_1_52 (ec5220_1133_1_694 q p) ec5220_1133_1_24 (ec5220_1133_1_579 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec5220_1133_1_52 (ec5220_1133_1_694 q p) ec5220_1133_1_24 (ec5220_1133_1_401 q p) (ec5220_1133_1_579 q p) (ec5220_1133_1_710 q p)

private theorem ec5220_1133_1_878 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1322295308) ec5220_1133_1_221 (ec5220_1133_1_873 q p) ec5220_1133_1_221 (ec5220_1133_1_873 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1322295308) ec5220_1133_1_221 (ec5220_1133_1_873 q p)

private theorem ec5220_1133_1_880 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1322295308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1322295308) ec5220_1133_1_221 (ec5220_1133_1_873 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1322295308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1322295308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1322295308) ec5220_1133_1_221 (ec5220_1133_1_873 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_221 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1322295308) ec5220_1133_1_221 (ec5220_1133_1_873 q p)

private theorem ec5220_1133_1_881 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1322295308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1322295308) ec5220_1133_1_221 (ec5220_1133_1_873 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1322295308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1322295308) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1322295308) ec5220_1133_1_221 (ec5220_1133_1_873 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1322295308) ec5220_1133_1_221 (ec5220_1133_1_873 q p)

private theorem ec5220_1133_1_882 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1322295308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1322295308) ec5220_1133_1_221 (ec5220_1133_1_873 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1322295308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1322295308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1322295308) ec5220_1133_1_221 (ec5220_1133_1_873 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_221 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1322295308) ec5220_1133_1_221 (ec5220_1133_1_873 q p)

private theorem ec5220_1133_1_883 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_879 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_879 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_879 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec5220_1133_1_879 q p)

private theorem ec5220_1133_1_884 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212628) ec5220_1133_1_107 (ec5220_1133_1_697 q p) ec5220_1133_1_54 (ec5220_1133_1_550 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_723 q p ec5220_1133_1_54 (ec5220_1133_1_445 q p) (ec5220_1133_1_550 q p) (ec5220_1133_1_720 q p)

private theorem ec5220_1133_1_887 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec5220_1133_1_95 ec5220_1133_1_566 ec5220_1133_1_11 ec5220_1133_1_239 :=
  ec5220_1133_1_605 ec5220_1133_1_11 ec5220_1133_1_411 ec5220_1133_1_239 ec5220_1133_1_825

private theorem ec5220_1133_1_888 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 237768) ec5220_1133_1_87 (ec5220_1133_1_574 q p) ec5220_1133_1_6 ec5220_1133_1_276 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_630 q p ec5220_1133_1_6 (ec5220_1133_1_417 q p) ec5220_1133_1_276 (ec5220_1133_1_834 q p)

private theorem ec5220_1133_1_889 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 457128) ec5220_1133_1_119 (ec5220_1133_1_575 q p) ec5220_1133_1_25 ec5220_1133_1_286 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_637 q p ec5220_1133_1_25 (ec5220_1133_1_415 q p) ec5220_1133_1_286 (ec5220_1133_1_835 q p)

private theorem ec5220_1133_1_890 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 696596) ec5220_1133_1_89 (ec5220_1133_1_571 q p) ec5220_1133_1_17 ec5220_1133_1_250 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_636 q p ec5220_1133_1_17 (ec5220_1133_1_416 q p) ec5220_1133_1_250 (ec5220_1133_1_833 q p)

private theorem ec5220_1133_1_891 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_879 q p) ec5220_1133_1_69 ec5220_1133_1_281 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_879 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec5220_1133_1_69) (Nat.mul n ec5220_1133_1_281) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec5220_1133_1_879 q p) ec5220_1133_1_69 ec5220_1133_1_281

private theorem ec5220_1133_1_894 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec5220_1133_1_105 ec5220_1133_1_653 ec5220_1133_1_2 ec5220_1133_1_255 :=
  ec5220_1133_1_672 ec5220_1133_1_2 ec5220_1133_1_34 ec5220_1133_1_255 ec5220_1133_1_854

private theorem ec5220_1133_1_896 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec5220_1133_1_105 (ec5220_1133_1_657 q p) ec5220_1133_1_2 ec5220_1133_1_255 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_691 q p ec5220_1133_1_2 (ec5220_1133_1_41 q p) ec5220_1133_1_255 (ec5220_1133_1_856 q p)

private theorem ec5220_1133_1_897 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2468) ec5220_1133_1_181 ec5220_1133_1_551 ec5220_1133_1_13 ec5220_1133_1_253 :=
  ec5220_1133_1_589 ec5220_1133_1_13 ec5220_1133_1_34 ec5220_1133_1_253 ec5220_1133_1_874

private theorem ec5220_1133_1_898 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42456055936) ec5220_1133_1_101 (ec5220_1133_1_656 q p) ec5220_1133_1_16 ec5220_1133_1_274 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_675 q p ec5220_1133_1_16 (ec5220_1133_1_404 q p) ec5220_1133_1_274 (ec5220_1133_1_855 q p)

private theorem ec5220_1133_1_899 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2637627396) ec5220_1133_1_66 (ec5220_1133_1_743 q p) ec5220_1133_1_27 ec5220_1133_1_277 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2637627396) ec5220_1133_1_66 (ec5220_1133_1_743 q p) ec5220_1133_1_27 (ec5220_1133_1_727 q p) ec5220_1133_1_277 (ec5220_1133_1_755 q p)

private theorem ec5220_1133_1_901 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1322295288) ec5220_1133_1_42 (ec5220_1133_1_748 q p) ec5220_1133_1_0 ec5220_1133_1_288 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1322295288) ec5220_1133_1_42 (ec5220_1133_1_748 q p) ec5220_1133_1_0 (ec5220_1133_1_732 q p) ec5220_1133_1_288 (ec5220_1133_1_761 q p)

private theorem ec5220_1133_1_902 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212628) ec5220_1133_1_107 (ec5220_1133_1_664 q p) ec5220_1133_1_30 ec5220_1133_1_295 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_703 q p ec5220_1133_1_30 (ec5220_1133_1_445 q p) ec5220_1133_1_295 (ec5220_1133_1_868 q p)

private theorem ec5220_1133_1_906 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212628) ec5220_1133_1_107 (ec5220_1133_1_697 q p) ec5220_1133_1_30 ec5220_1133_1_295 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_723 q p ec5220_1133_1_30 (ec5220_1133_1_473 q p) ec5220_1133_1_295 (ec5220_1133_1_884 q p)

private theorem ec5220_1133_1_907 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec5220_1133_1_52 (ec5220_1133_1_694 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec5220_1133_1_559 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_52 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_713 q p (nat_lit 1) (ec5220_1133_1_559 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec5220_1133_1_877 q p)

private theorem ec5220_1133_1_908 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2468) ec5220_1133_1_181 ec5220_1133_1_551) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec5220_1133_1_69) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_181 (nat_lit 1)) :=
  ec5220_1133_1_588 (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2468)) ec5220_1133_1_897

private theorem ec5220_1133_1_909 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2637627400) ec5220_1133_1_112 (ec5220_1133_1_774 q p) ec5220_1133_1_38 (ec5220_1133_1_747 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_786 q p ec5220_1133_1_38 ec5220_1133_1_135 (ec5220_1133_1_747 q p) (ec5220_1133_1_785 q p)

private theorem ec5220_1133_1_913 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 42456055936) ec5220_1133_1_101 (ec5220_1133_1_656 q p)) ec5220_1133_1_69 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_101 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_674 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 42456055936)) (ec5220_1133_1_898 q p)

private theorem ec5220_1133_1_914 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10586161184) ec5220_1133_1_99 (ec5220_1133_1_791 q p) ec5220_1133_1_64 (ec5220_1133_1_661 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_803 q p ec5220_1133_1_64 (ec5220_1133_1_594 q p) (ec5220_1133_1_661 q p) (ec5220_1133_1_806 q p)

private theorem ec5220_1133_1_916 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5171072) ec5220_1133_1_187 (ec5220_1133_1_799 q p) ec5220_1133_1_106 (ec5220_1133_1_670 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_813 q p ec5220_1133_1_106 (ec5220_1133_1_594 q p) (ec5220_1133_1_670 q p) (ec5220_1133_1_815 q p)

private theorem ec5220_1133_1_918 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2637627396) ec5220_1133_1_66 (ec5220_1133_1_743 q p)) ec5220_1133_1_69 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_66 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_753 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2637627396)) (ec5220_1133_1_899 q p)

private theorem ec5220_1133_1_921 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2637627404) ec5220_1133_1_120 (ec5220_1133_1_823 q p) ec5220_1133_1_53 (ec5220_1133_1_660 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_827 q p ec5220_1133_1_53 (ec5220_1133_1_706 q p) (ec5220_1133_1_660 q p) (ec5220_1133_1_828 q p)

private theorem ec5220_1133_1_923 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2637627400) ec5220_1133_1_112 (ec5220_1133_1_774 q p) ec5220_1133_1_26 ec5220_1133_1_267 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_786 q p ec5220_1133_1_26 (ec5220_1133_1_732 q p) ec5220_1133_1_267 (ec5220_1133_1_909 q p)

private theorem ec5220_1133_1_924 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec5220_1133_1_113 (ec5220_1133_1_844 q p) ec5220_1133_1_68 (ec5220_1133_1_744 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_853 q p ec5220_1133_1_68 (ec5220_1133_1_732 q p) (ec5220_1133_1_744 q p) (ec5220_1133_1_850 q p)

private theorem ec5220_1133_1_925 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10586161184) ec5220_1133_1_99 (ec5220_1133_1_791 q p) ec5220_1133_1_12 ec5220_1133_1_266 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_803 q p ec5220_1133_1_12 (ec5220_1133_1_582 q p) ec5220_1133_1_266 (ec5220_1133_1_914 q p)

private theorem ec5220_1133_1_926 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5171072) ec5220_1133_1_187 (ec5220_1133_1_799 q p) ec5220_1133_1_57 (ec5220_1133_1_552 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_813 q p ec5220_1133_1_57 (ec5220_1133_1_417 q p) (ec5220_1133_1_552 q p) (ec5220_1133_1_916 q p)

private theorem ec5220_1133_1_930 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec5220_1133_1_113 (ec5220_1133_1_859 q p) ec5220_1133_1_68 (ec5220_1133_1_847 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_866 q p ec5220_1133_1_68 ec5220_1133_1_135 (ec5220_1133_1_847 q p) (ec5220_1133_1_860 q p)

private theorem ec5220_1133_1_931 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec5220_1133_1_93 (ec5220_1133_1_858 q p) ec5220_1133_1_52 (ec5220_1133_1_848 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_862 q p ec5220_1133_1_52 ec5220_1133_1_135 (ec5220_1133_1_848 q p) (ec5220_1133_1_870 q p)

private theorem ec5220_1133_1_933 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2637627404) ec5220_1133_1_120 (ec5220_1133_1_823 q p) ec5220_1133_1_29 ec5220_1133_1_257 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_827 q p ec5220_1133_1_29 (ec5220_1133_1_582 q p) ec5220_1133_1_257 (ec5220_1133_1_921 q p)

private theorem ec5220_1133_1_934 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1322295308) ec5220_1133_1_221 (ec5220_1133_1_873 q p) ec5220_1133_1_98 (ec5220_1133_1_857 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_881 q p ec5220_1133_1_98 ec5220_1133_1_135 (ec5220_1133_1_857 q p) (ec5220_1133_1_878 q p)

private theorem ec5220_1133_1_936 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2637627400) ec5220_1133_1_112 (ec5220_1133_1_774 q p)) ec5220_1133_1_69 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_112 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_784 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2637627400)) (ec5220_1133_1_923 q p)

private theorem ec5220_1133_1_938 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10586161184) ec5220_1133_1_99 (ec5220_1133_1_791 q p)) ec5220_1133_1_69 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_99 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_801 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10586161184)) (ec5220_1133_1_925 q p)

private theorem ec5220_1133_1_940 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5171072) ec5220_1133_1_187 (ec5220_1133_1_799 q p) ec5220_1133_1_1 ec5220_1133_1_293 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_813 q p ec5220_1133_1_1 (ec5220_1133_1_473 q p) ec5220_1133_1_293 (ec5220_1133_1_926 q p)

private theorem ec5220_1133_1_943 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec5220_1133_1_113 (ec5220_1133_1_844 q p)) (ec5220_1133_1_727 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_113 ec5220_1133_1_8) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_852 q p ec5220_1133_1_8 (ec5220_1133_1_727 q p) ec5220_1133_1_236 (ec5220_1133_1_924 q p)

private theorem ec5220_1133_1_944 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec5220_1133_1_113 (ec5220_1133_1_844 q p) ec5220_1133_1_8 ec5220_1133_1_236 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_853 q p ec5220_1133_1_8 (ec5220_1133_1_727 q p) ec5220_1133_1_236 (ec5220_1133_1_924 q p)

private theorem ec5220_1133_1_946 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5171072) ec5220_1133_1_187 (ec5220_1133_1_799 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec5220_1133_1_69) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_187 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_814 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5171072)) (ec5220_1133_1_940 q p)

private theorem ec5220_1133_1_947 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_712 q p) (Nat.add ec5220_1133_1_296 ec5220_1133_1_97) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec5220_1133_1_712 q p) (ec5220_1133_1_414 q p) (ec5220_1133_1_559 q p) ec5220_1133_1_296 ec5220_1133_1_97 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec5220_1133_1_712 q p) (ec5220_1133_1_401 q p) ec5220_1133_1_212 (nat_lit 2) (ec5220_1133_1_713 q p ec5220_1133_1_24 (ec5220_1133_1_401 q p) (ec5220_1133_1_579 q p) (ec5220_1133_1_710 q p))) (ec5220_1133_1_714 q p (nat_lit 1) (ec5220_1133_1_559 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec5220_1133_1_877 q p)) (ec5220_1133_1_769 q p)

private theorem ec5220_1133_1_948 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p) ec5220_1133_1_518 (ec5220_1133_1_945 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)

private theorem ec5220_1133_1_949 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108688) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108688) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108688) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)

private theorem ec5220_1133_1_950 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108688) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108688) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108688) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_518 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)

private theorem ec5220_1133_1_952 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108688) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108688) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108688) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_518 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)

private theorem ec5220_1133_1_953 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec5220_1133_1_951 q p)

private theorem ec5220_1133_1_954 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec5220_1133_1_951 q p)

private theorem ec5220_1133_1_955 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec5220_1133_1_951 q p)

private theorem ec5220_1133_1_956 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec5220_1133_1_951 q p)

private theorem ec5220_1133_1_957 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec5220_1133_1_951 q p)

private theorem ec5220_1133_1_958 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec5220_1133_1_951 q p)

private theorem ec5220_1133_1_959 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec5220_1133_1_951 q p)

private theorem ec5220_1133_1_960 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec5220_1133_1_951 q p)

private theorem ec5220_1133_1_961 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec5220_1133_1_951 q p)

private theorem ec5220_1133_1_963 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (ec5220_1133_1_41 q p) ec5220_1133_1_587 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (ec5220_1133_1_41 q p)) (Nat.mul n ec5220_1133_1_587) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_960 q p (ec5220_1133_1_41 q p) ec5220_1133_1_587

private theorem ec5220_1133_1_964 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec5220_1133_1_93 (ec5220_1133_1_858 q p) ec5220_1133_1_24 (ec5220_1133_1_749 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_862 q p ec5220_1133_1_24 (ec5220_1133_1_732 q p) (ec5220_1133_1_749 q p) (ec5220_1133_1_931 q p)

private theorem ec5220_1133_1_965 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec5220_1133_1_113 (ec5220_1133_1_859 q p)) (ec5220_1133_1_732 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_113 ec5220_1133_1_8) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_861 q p ec5220_1133_1_8 (ec5220_1133_1_732 q p) (ec5220_1133_1_750 q p) (ec5220_1133_1_930 q p)

private theorem ec5220_1133_1_966 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec5220_1133_1_113 (ec5220_1133_1_859 q p) ec5220_1133_1_8 (ec5220_1133_1_750 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_866 q p ec5220_1133_1_8 (ec5220_1133_1_732 q p) (ec5220_1133_1_750 q p) (ec5220_1133_1_930 q p)

private theorem ec5220_1133_1_967 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1322295308) ec5220_1133_1_221 (ec5220_1133_1_873 q p) ec5220_1133_1_40 (ec5220_1133_1_772 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_881 q p ec5220_1133_1_40 (ec5220_1133_1_732 q p) (ec5220_1133_1_772 q p) (ec5220_1133_1_934 q p)

private theorem ec5220_1133_1_969 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1322295308) ec5220_1133_1_221 (ec5220_1133_1_873 q p) ec5220_1133_1_19 ec5220_1133_1_232 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_881 q p ec5220_1133_1_19 (ec5220_1133_1_742 q p) ec5220_1133_1_232 (ec5220_1133_1_967 q p)

private theorem ec5220_1133_1_970 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec5220_1133_1_516 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40004) ec5220_1133_1_48 ec5220_1133_1_581 (Nat.add ec5220_1133_1_299 ec5220_1133_1_398) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec5220_1133_1_516 (nat_lit 0) (ec5220_1133_1_74 ec5220_1133_1_18) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec5220_1133_1_618) (ec5220_1133_1_629 ec5220_1133_1_18 ec5220_1133_1_516 ec5220_1133_1_275 ec5220_1133_1_623) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec5220_1133_1_618 ec5220_1133_1_299 ec5220_1133_1_398 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec5220_1133_1_618 ec5220_1133_1_213 Bool.true (nat_lit 9999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec5220_1133_1_618 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec5220_1133_1_69 (nat_lit 0) ec5220_1133_1_104 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec5220_1133_1_618) (ec5220_1133_1_626 (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec5220_1133_1_837) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec5220_1133_1_618 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) ec5220_1133_1_69) ec5220_1133_1_516 ec5220_1133_1_179 ec5220_1133_1_184 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec5220_1133_1_618 ec5220_1133_1_69 ec5220_1133_1_102 (nat_lit 10000) (ec5220_1133_1_629 (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec5220_1133_1_837)) (ec5220_1133_1_626 ec5220_1133_1_18 ec5220_1133_1_516 ec5220_1133_1_275 ec5220_1133_1_623) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec5220_1133_1_516 ec5220_1133_1_69 Bool.false (nat_lit 10000) (nat_lit 0) ec5220_1133_1_480)))

private theorem ec5220_1133_1_971 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec5220_1133_1_516) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_14 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec5220_1133_1_516 (ec5220_1133_1_14 q p) (ec5220_1133_1_20 q p) ec5220_1133_1_970

private theorem ec5220_1133_1_972 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec5220_1133_1_14 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec5220_1133_1_516 (ec5220_1133_1_14 q p) ec5220_1133_1_970 (ec5220_1133_1_20 q p)

private theorem ec5220_1133_1_973 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec5220_1133_1_14 q p) ec5220_1133_1_39) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec5220_1133_1_349 q p).1 (ec5220_1133_1_972 q p)

private theorem ec5220_1133_1_974 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec5220_1133_1_428 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec5220_1133_1_448 q p).1 ((ec5220_1133_1_418 q p).1 ((ec5220_1133_1_351 q p).1 (ec5220_1133_1_972 q p)))

private theorem ec5220_1133_1_975 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1322295308) ec5220_1133_1_221 (ec5220_1133_1_873 q p)) ec5220_1133_1_69 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_221 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_882 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1322295308)) (ec5220_1133_1_969 q p)

private theorem ec5220_1133_1_976 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (@Max.max Real Real.instMax (ec5220_1133_1_700 q p) ec5220_1133_1_80) (ec5220_1133_1_700 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.max_rules (ec5220_1133_1_700 q p) ec5220_1133_1_80).2.2.2 ((ec5220_1133_1_696 q p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12) ec5220_1133_1_52 (ec5220_1133_1_694 q p) ec5220_1133_1_508 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec5220_1133_1_559 q p) (nat_lit 0) ec5220_1133_1_116 (ec5220_1133_1_716 q p) (ec5220_1133_1_907 q p) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec5220_1133_1_771 q p Bool.false Bool.false (ec5220_1133_1_739 q p Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec5220_1133_1_712 q p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec5220_1133_1_401 q p) (nat_lit 0) ec5220_1133_1_172 (ec5220_1133_1_717 q p) (ec5220_1133_1_876 q p) (ec5220_1133_1_297 q p))) (ec5220_1133_1_947 q p))) (ec5220_1133_1_650 q p))

private theorem ec5220_1133_1_977 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p) ec5220_1133_1_514 (ec5220_1133_1_942 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_949 q p ec5220_1133_1_514 ec5220_1133_1_520 (ec5220_1133_1_942 q p) (ec5220_1133_1_948 q p)

private theorem ec5220_1133_1_978 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p) ec5220_1133_1_506 (ec5220_1133_1_941 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_949 q p ec5220_1133_1_506 (ec5220_1133_1_415 q p) (ec5220_1133_1_941 q p) (ec5220_1133_1_977 q p)

private theorem ec5220_1133_1_979 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) ec5220_1133_1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_518 ec5220_1133_1_493) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_952 q p ec5220_1133_1_493 ec5220_1133_1_36 (ec5220_1133_1_939 q p) (ec5220_1133_1_978 q p)

private theorem ec5220_1133_1_980 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p) ec5220_1133_1_493 (ec5220_1133_1_939 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_949 q p ec5220_1133_1_493 ec5220_1133_1_36 (ec5220_1133_1_939 q p) (ec5220_1133_1_978 q p)

private theorem ec5220_1133_1_981 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p) ec5220_1133_1_478 (ec5220_1133_1_937 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_949 q p ec5220_1133_1_478 (ec5220_1133_1_417 q p) (ec5220_1133_1_937 q p) (ec5220_1133_1_980 q p)

private theorem ec5220_1133_1_982 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec5220_1133_1_681 (Nat.add ec5220_1133_1_444 ec5220_1133_1_474) (Bool.or Bool.false Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec5220_1133_1_681 ec5220_1133_1_444 ec5220_1133_1_474 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec5220_1133_1_681 ec5220_1133_1_126 ec5220_1133_1_84 ec5220_1133_1_230 ec5220_1133_1_317 (ec5220_1133_1_689 ec5220_1133_1_69 ec5220_1133_1_164 (nat_lit 425) (ec5220_1133_1_682 (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1956)) ec5220_1133_1_894)) (ec5220_1133_1_693 ec5220_1133_1_34 ec5220_1133_1_279 (nat_lit 32) (ec5220_1133_1_677 ec5220_1133_1_2 ec5220_1133_1_34 ec5220_1133_1_255 ec5220_1133_1_854)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 2468) ec5220_1133_1_181 ec5220_1133_1_551 (Nat.add ec5220_1133_1_490 ec5220_1133_1_725) ec5220_1133_1_126 ec5220_1133_1_84 (Nat.mul (nat_lit 425) ec5220_1133_1_263) (Nat.mul (nat_lit 32) ec5220_1133_1_338) (ec5220_1133_1_595 ec5220_1133_1_69 ec5220_1133_1_263 (nat_lit 425) (ec5220_1133_1_590 (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2468)) ec5220_1133_1_897)) (ec5220_1133_1_598 ec5220_1133_1_34 ec5220_1133_1_338 (nat_lit 32) (ec5220_1133_1_588 ec5220_1133_1_13 ec5220_1133_1_34 ec5220_1133_1_253 ec5220_1133_1_874)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec5220_1133_1_596 ec5220_1133_1_490 ec5220_1133_1_725 Bool.false Bool.false (ec5220_1133_1_597 ec5220_1133_1_468 Bool.false (nat_lit 127) (ec5220_1133_1_599 ec5220_1133_1_69 ec5220_1133_1_36 ec5220_1133_1_262 ec5220_1133_1_362 ec5220_1133_1_908 (ec5220_1133_1_590 ec5220_1133_1_46 ec5220_1133_1_36 ec5220_1133_1_403 ec5220_1133_1_822) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec5220_1133_1_69 ec5220_1133_1_411 ec5220_1133_1_36 ec5220_1133_1_640 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec5220_1133_1_36 ec5220_1133_1_411 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true))))) (ec5220_1133_1_596 ec5220_1133_1_505 ec5220_1133_1_580 Bool.false Bool.false (ec5220_1133_1_599 ec5220_1133_1_144 ec5220_1133_1_78 ec5220_1133_1_320 ec5220_1133_1_400 (ec5220_1133_1_598 ec5220_1133_1_69 ec5220_1133_1_262 (nat_lit 297) ec5220_1133_1_908) (ec5220_1133_1_595 ec5220_1133_1_35 ec5220_1133_1_383 (nat_lit 32) (ec5220_1133_1_590 ec5220_1133_1_91 ec5220_1133_1_35 ec5220_1133_1_501 ec5220_1133_1_592)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 7312) ec5220_1133_1_117 ec5220_1133_1_500 (Nat.add ec5220_1133_1_484 ec5220_1133_1_482) ec5220_1133_1_144 ec5220_1133_1_78 (Nat.mul (nat_lit 297) ec5220_1133_1_162) (Nat.mul (nat_lit 32) ec5220_1133_1_272) (ec5220_1133_1_544 ec5220_1133_1_69 ec5220_1133_1_162 (nat_lit 297) (ec5220_1133_1_533 (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7312)) ec5220_1133_1_836)) (ec5220_1133_1_537 ec5220_1133_1_35 ec5220_1133_1_272 (nat_lit 32) (ec5220_1133_1_535 ec5220_1133_1_4 ec5220_1133_1_35 ec5220_1133_1_270 ec5220_1133_1_752)) (nat_lit 3) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec5220_1133_1_536 ec5220_1133_1_484 ec5220_1133_1_482 Bool.false Bool.false (ec5220_1133_1_541 ec5220_1133_1_457 Bool.false (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec5220_1133_1_536 ec5220_1133_1_144 ec5220_1133_1_75 ec5220_1133_1_240 ec5220_1133_1_379 (ec5220_1133_1_537 ec5220_1133_1_69 ec5220_1133_1_192 (nat_lit 297) (ec5220_1133_1_535 (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7312)) ec5220_1133_1_836)) (ec5220_1133_1_544 ec5220_1133_1_37 ec5220_1133_1_337 (nat_lit 128) (ec5220_1133_1_533 ec5220_1133_1_56 ec5220_1133_1_37 ec5220_1133_1_402 ec5220_1133_1_531)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 5776) ec5220_1133_1_95 ec5220_1133_1_566 (Nat.add ec5220_1133_1_433 ec5220_1133_1_479) ec5220_1133_1_144 ec5220_1133_1_75 (Nat.mul (nat_lit 297) ec5220_1133_1_188) (Nat.mul (nat_lit 128) ec5220_1133_1_329) (ec5220_1133_1_613 ec5220_1133_1_69 ec5220_1133_1_188 (nat_lit 297) (ec5220_1133_1_610 (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776)) ec5220_1133_1_887)) (ec5220_1133_1_611 ec5220_1133_1_37 ec5220_1133_1_329 (nat_lit 128) (ec5220_1133_1_604 ec5220_1133_1_62 ec5220_1133_1_37 ec5220_1133_1_517 ec5220_1133_1_606)) (nat_lit 1) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec5220_1133_1_600 ec5220_1133_1_433 ec5220_1133_1_479 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec5220_1133_1_600 ec5220_1133_1_408 Bool.false (nat_lit 593) (ec5220_1133_1_612 ec5220_1133_1_69 ec5220_1133_1_411 ec5220_1133_1_215 ec5220_1133_1_287 (ec5220_1133_1_604 (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776)) ec5220_1133_1_887) (ec5220_1133_1_610 ec5220_1133_1_11 ec5220_1133_1_411 ec5220_1133_1_239 ec5220_1133_1_825) ec5220_1133_1_640)) (ec5220_1133_1_612 ec5220_1133_1_421 ec5220_1133_1_85 ec5220_1133_1_346 ec5220_1133_1_358 (ec5220_1133_1_611 ec5220_1133_1_411 ec5220_1133_1_289 (nat_lit 594) (ec5220_1133_1_604 ec5220_1133_1_11 ec5220_1133_1_411 ec5220_1133_1_239 ec5220_1133_1_825)) (ec5220_1133_1_613 ec5220_1133_1_37 ec5220_1133_1_324 (nat_lit 256) (ec5220_1133_1_610 ec5220_1133_1_62 ec5220_1133_1_37 ec5220_1133_1_517 ec5220_1133_1_606)) ec5220_1133_1_306))))) (ec5220_1133_1_541 ec5220_1133_1_465 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec5220_1133_1_536 ec5220_1133_1_77 ec5220_1133_1_35 ec5220_1133_1_382 ec5220_1133_1_284 (ec5220_1133_1_537 ec5220_1133_1_37 ec5220_1133_1_325 (nat_lit 4) (ec5220_1133_1_535 ec5220_1133_1_56 ec5220_1133_1_37 ec5220_1133_1_402 ec5220_1133_1_531)) (ec5220_1133_1_533 ec5220_1133_1_4 ec5220_1133_1_35 ec5220_1133_1_270 ec5220_1133_1_752) ec5220_1133_1_154))))) (ec5220_1133_1_597 ec5220_1133_1_569 Bool.false (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec5220_1133_1_591 ec5220_1133_1_292 ec5220_1133_1_34 ec5220_1133_1_513 ec5220_1133_1_331 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec5220_1133_1_591 ec5220_1133_1_70 ec5220_1133_1_35 ec5220_1133_1_388 ec5220_1133_1_385 (ec5220_1133_1_598 ec5220_1133_1_36 ec5220_1133_1_368 (nat_lit 4) (ec5220_1133_1_588 ec5220_1133_1_46 ec5220_1133_1_36 ec5220_1133_1_403 ec5220_1133_1_822)) (ec5220_1133_1_588 ec5220_1133_1_91 ec5220_1133_1_35 ec5220_1133_1_501 ec5220_1133_1_592)) (ec5220_1133_1_590 ec5220_1133_1_13 ec5220_1133_1_34 ec5220_1133_1_253 ec5220_1133_1_874) ec5220_1133_1_298)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec5220_1133_1_681 ec5220_1133_1_439 Bool.false (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec5220_1133_1_681 ec5220_1133_1_34 ec5220_1133_1_520 ec5220_1133_1_246 ec5220_1133_1_308 (ec5220_1133_1_682 ec5220_1133_1_2 ec5220_1133_1_34 ec5220_1133_1_255 ec5220_1133_1_854) (ec5220_1133_1_677 ec5220_1133_1_51 ec5220_1133_1_520 ec5220_1133_1_406 ec5220_1133_1_680) ec5220_1133_1_665))

private theorem ec5220_1133_1_983 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) (ec5220_1133_1_445 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_518 ec5220_1133_1_470) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_952 q p ec5220_1133_1_470 (ec5220_1133_1_445 q p) (ec5220_1133_1_932 q p) (ec5220_1133_1_981 q p)

private theorem ec5220_1133_1_984 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec5220_1133_1_445 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_518 ec5220_1133_1_470) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_950 q p ec5220_1133_1_470 (ec5220_1133_1_445 q p) (ec5220_1133_1_932 q p) (ec5220_1133_1_981 q p)

private theorem ec5220_1133_1_985 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p) ec5220_1133_1_470 (ec5220_1133_1_932 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_949 q p ec5220_1133_1_470 (ec5220_1133_1_445 q p) (ec5220_1133_1_932 q p) (ec5220_1133_1_981 q p)

private theorem ec5220_1133_1_986 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec5220_1133_1_742 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec5220_1133_1_93 (ec5220_1133_1_858 q p) (Nat.add ec5220_1133_1_348 ec5220_1133_1_576) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec5220_1133_1_742 q p) (nat_lit 0) (ec5220_1133_1_130 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec5220_1133_1_865 q p)) (ec5220_1133_1_863 q p (nat_lit 1) (ec5220_1133_1_742 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec5220_1133_1_964 q p)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec5220_1133_1_872 q p ec5220_1133_1_348 ec5220_1133_1_576 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec5220_1133_1_865 q p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec5220_1133_1_732 q p) (nat_lit 0) ec5220_1133_1_285 (ec5220_1133_1_871 q p) (ec5220_1133_1_864 q p ec5220_1133_1_24 (ec5220_1133_1_732 q p) (ec5220_1133_1_749 q p) (ec5220_1133_1_931 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec5220_1133_1_728 q p)).1) (ec5220_1133_1_872 q p ec5220_1133_1_365 ec5220_1133_1_512 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec5220_1133_1_865 q p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec5220_1133_1_135 (nat_lit 0) ec5220_1133_1_319 (ec5220_1133_1_871 q p) (ec5220_1133_1_864 q p ec5220_1133_1_52 ec5220_1133_1_135 (ec5220_1133_1_848 q p) (ec5220_1133_1_870 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 16) ec5220_1133_1_68 ec5220_1133_1_431 (Nat.add ec5220_1133_1_303 ec5220_1133_1_395) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec5220_1133_1_135 (nat_lit 0) (ec5220_1133_1_71 ec5220_1133_1_8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec5220_1133_1_495) (ec5220_1133_1_494 ec5220_1133_1_8 ec5220_1133_1_135 ec5220_1133_1_236 ec5220_1133_1_496) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec5220_1133_1_495 ec5220_1133_1_303 ec5220_1133_1_395 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec5220_1133_1_495 ec5220_1133_1_197 Bool.true (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec5220_1133_1_495 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec5220_1133_1_69 (nat_lit 0) ec5220_1133_1_94 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec5220_1133_1_495) (ec5220_1133_1_499 (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) ec5220_1133_1_715) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec5220_1133_1_495 ec5220_1133_1_131 ec5220_1133_1_135 ec5220_1133_1_167 ec5220_1133_1_206 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec5220_1133_1_495 ec5220_1133_1_69 ec5220_1133_1_118 (nat_lit 3) (ec5220_1133_1_494 (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) ec5220_1133_1_715)) (ec5220_1133_1_499 ec5220_1133_1_8 ec5220_1133_1_135 ec5220_1133_1_236 ec5220_1133_1_496) ec5220_1133_1_429)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec5220_1133_1_865 q p) (ec5220_1133_1_741 q p) (ec5220_1133_1_742 q p) ec5220_1133_1_441 ec5220_1133_1_178 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec5220_1133_1_865 q p) (ec5220_1133_1_732 q p) ec5220_1133_1_135 ec5220_1133_1_254 ec5220_1133_1_310 (ec5220_1133_1_863 q p ec5220_1133_1_24 (ec5220_1133_1_732 q p) (ec5220_1133_1_749 q p) (ec5220_1133_1_931 q p)) (ec5220_1133_1_863 q p ec5220_1133_1_52 ec5220_1133_1_135 (ec5220_1133_1_848 q p) (ec5220_1133_1_870 q p))) (ec5220_1133_1_864 q p (nat_lit 1) (ec5220_1133_1_742 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec5220_1133_1_964 q p)) (ec5220_1133_1_736 q p))))

private theorem ec5220_1133_1_987 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec5220_1133_1_742 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec5220_1133_1_732 q p))) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec5220_1133_1_742 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 1) (ec5220_1133_1_732 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.true Bool.false Bool.false (nat_lit 0) (nat_lit 1) (ec5220_1133_1_742 q p) (ec5220_1133_1_732 q p) (ec5220_1133_1_986 q p)

private theorem ec5220_1133_1_988 :
    @LE.le Real Real.instLE ec5220_1133_1_126 ec5220_1133_1_534 :=
  ec5220_1133_1_194 ec5220_1133_1_653 (Nat.add ec5220_1133_1_444 ec5220_1133_1_474) ec5220_1133_1_126 ec5220_1133_1_534 ec5220_1133_1_251 (Nat.mul (nat_lit 32) ec5220_1133_1_330) (ec5220_1133_1_693 ec5220_1133_1_69 ec5220_1133_1_220 (nat_lit 425) (ec5220_1133_1_677 (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1956)) ec5220_1133_1_894)) (ec5220_1133_1_689 ec5220_1133_1_520 ec5220_1133_1_330 (nat_lit 32) (ec5220_1133_1_682 ec5220_1133_1_51 ec5220_1133_1_520 ec5220_1133_1_406 ec5220_1133_1_680)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false ec5220_1133_1_982

private theorem ec5220_1133_1_989 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) (ec5220_1133_1_473 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_518 ec5220_1133_1_442) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_952 q p ec5220_1133_1_442 (ec5220_1133_1_473 q p) (ec5220_1133_1_927 q p) (ec5220_1133_1_985 q p)

private theorem ec5220_1133_1_990 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p) ec5220_1133_1_442 (ec5220_1133_1_927 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_949 q p ec5220_1133_1_442 (ec5220_1133_1_473 q p) (ec5220_1133_1_927 q p) (ec5220_1133_1_985 q p)

private theorem ec5220_1133_1_991 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec5220_1133_1_473 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_518 ec5220_1133_1_442) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_950 q p ec5220_1133_1_442 (ec5220_1133_1_473 q p) (ec5220_1133_1_927 q p) (ec5220_1133_1_985 q p)

private theorem ec5220_1133_1_992 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_685 q p) (Nat.add ec5220_1133_1_230 ec5220_1133_1_375) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_699 q p ec5220_1133_1_126 ec5220_1133_1_534 ec5220_1133_1_230 ec5220_1133_1_375 (ec5220_1133_1_695 q p ec5220_1133_1_69 ec5220_1133_1_164 (nat_lit 425) (ec5220_1133_1_683 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1956)) (ec5220_1133_1_896 q p))) (ec5220_1133_1_698 q p ec5220_1133_1_520 ec5220_1133_1_308 (nat_lit 32) (ec5220_1133_1_687 q p ec5220_1133_1_51 ec5220_1133_1_520 (ec5220_1133_1_412 q p) (ec5220_1133_1_690 q p))) ec5220_1133_1_988

private theorem ec5220_1133_1_993 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_685 q p) ec5220_1133_1_475 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_685 q p) (Nat.add ec5220_1133_1_467 ec5220_1133_1_475) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec5220_1133_1_685 q p) ec5220_1133_1_467 ec5220_1133_1_475 Bool.false Bool.false (ec5220_1133_1_992 q p)

private theorem ec5220_1133_1_994 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (ec5220_1133_1_449 q p) ec5220_1133_1_655 → @Eq Real (ec5220_1133_1_473 q p) (ec5220_1133_1_449 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_651 ec5220_1133_1_655) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_953 q p (ec5220_1133_1_473 q p) (ec5220_1133_1_449 q p) ec5220_1133_1_651 ec5220_1133_1_655 (ec5220_1133_1_991 q p)

private theorem ec5220_1133_1_995 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec5220_1133_1_567 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_518 ec5220_1133_1_425) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_950 q p ec5220_1133_1_425 (ec5220_1133_1_567 q p) (ec5220_1133_1_922 q p) (ec5220_1133_1_990 q p)

private theorem ec5220_1133_1_996 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p) ec5220_1133_1_425 (ec5220_1133_1_922 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_949 q p ec5220_1133_1_425 (ec5220_1133_1_567 q p) (ec5220_1133_1_922 q p) (ec5220_1133_1_990 q p)

private theorem ec5220_1133_1_997 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) (ec5220_1133_1_567 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_518 ec5220_1133_1_425) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_952 q p ec5220_1133_1_425 (ec5220_1133_1_567 q p) (ec5220_1133_1_922 q p) (ec5220_1133_1_990 q p)

private theorem ec5220_1133_1_998 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_685 q p) (Nat.add ec5220_1133_1_467 ec5220_1133_1_475) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_993 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec5220_1133_1_685 q p) ec5220_1133_1_443 Bool.false (nat_lit 31) (ec5220_1133_1_699 q p ec5220_1133_1_520 (ec5220_1133_1_41 q p) ec5220_1133_1_330 ec5220_1133_1_279 (ec5220_1133_1_683 q p ec5220_1133_1_51 ec5220_1133_1_520 (ec5220_1133_1_412 q p) (ec5220_1133_1_690 q p)) (ec5220_1133_1_687 q p ec5220_1133_1_2 (ec5220_1133_1_41 q p) ec5220_1133_1_255 (ec5220_1133_1_856 q p)) (ec5220_1133_1_971 q p)))

private theorem ec5220_1133_1_999 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (ec5220_1133_1_473 q p) ec5220_1133_1_652 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_567 q p) (ec5220_1133_1_473 q p)) (Nat.add ec5220_1133_1_648 ec5220_1133_1_652) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_961 q p (ec5220_1133_1_567 q p) (ec5220_1133_1_473 q p) ec5220_1133_1_648 ec5220_1133_1_652 (ec5220_1133_1_997 q p)

private theorem ec5220_1133_1_1000 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_417 q p) ec5220_1133_1_36) ec5220_1133_1_798 → @Eq Real (ec5220_1133_1_567 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_417 q p) ec5220_1133_1_36) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_649 ec5220_1133_1_798) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_953 q p (ec5220_1133_1_567 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_417 q p) ec5220_1133_1_36) ec5220_1133_1_649 ec5220_1133_1_798 (ec5220_1133_1_995 q p)

private theorem ec5220_1133_1_1001 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) (ec5220_1133_1_709 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_518 ec5220_1133_1_407) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_952 q p ec5220_1133_1_407 (ec5220_1133_1_709 q p) (ec5220_1133_1_920 q p) (ec5220_1133_1_996 q p)

private theorem ec5220_1133_1_1002 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p) ec5220_1133_1_407 (ec5220_1133_1_920 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_949 q p ec5220_1133_1_407 (ec5220_1133_1_709 q p) (ec5220_1133_1_920 q p) (ec5220_1133_1_996 q p)

private theorem ec5220_1133_1_1003 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec5220_1133_1_709 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_518 ec5220_1133_1_407) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_950 q p ec5220_1133_1_407 (ec5220_1133_1_709 q p) (ec5220_1133_1_920 q p) (ec5220_1133_1_996 q p)

private theorem ec5220_1133_1_1004 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec5220_1133_1_126 (ec5220_1133_1_92 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_194 (ec5220_1133_1_657 q p) (Nat.add ec5220_1133_1_467 ec5220_1133_1_475) ec5220_1133_1_126 (ec5220_1133_1_92 q p) ec5220_1133_1_251 (Nat.mul (nat_lit 32) ec5220_1133_1_246) (ec5220_1133_1_698 q p ec5220_1133_1_69 ec5220_1133_1_220 (nat_lit 425) (ec5220_1133_1_687 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1956)) (ec5220_1133_1_896 q p))) (ec5220_1133_1_695 q p (ec5220_1133_1_41 q p) ec5220_1133_1_246 (nat_lit 32) (ec5220_1133_1_683 q p ec5220_1133_1_2 (ec5220_1133_1_41 q p) ec5220_1133_1_255 (ec5220_1133_1_856 q p))) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec5220_1133_1_998 q p)

private theorem ec5220_1133_1_1005 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_417 q p) ec5220_1133_1_36) (Nat.add ec5220_1133_1_658 ec5220_1133_1_662) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_961 q p (ec5220_1133_1_417 q p) ec5220_1133_1_36 ec5220_1133_1_658 ec5220_1133_1_662 (ec5220_1133_1_952 q p ec5220_1133_1_478 (ec5220_1133_1_417 q p) (ec5220_1133_1_937 q p) (ec5220_1133_1_980 q p)) (ec5220_1133_1_979 q p)

private theorem ec5220_1133_1_1006 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_617 q p) (Nat.add ec5220_1133_1_245 ec5220_1133_1_371) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec5220_1133_1_617 q p) ec5220_1133_1_126 (ec5220_1133_1_92 q p) ec5220_1133_1_245 ec5220_1133_1_371 (ec5220_1133_1_643 q p ec5220_1133_1_69 ec5220_1133_1_176 (nat_lit 425) (ec5220_1133_1_616 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 457128)) (ec5220_1133_1_889 q p))) (ec5220_1133_1_647 q p (ec5220_1133_1_41 q p) ec5220_1133_1_341 (nat_lit 32) (ec5220_1133_1_628 q p ec5220_1133_1_49 (ec5220_1133_1_41 q p) (ec5220_1133_1_521 q p) (ec5220_1133_1_620 q p))) (ec5220_1133_1_1004 q p)

private theorem ec5220_1133_1_1007 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_625 q p) (Nat.add ec5220_1133_1_238 ec5220_1133_1_374) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec5220_1133_1_625 q p) ec5220_1133_1_126 (ec5220_1133_1_92 q p) ec5220_1133_1_238 ec5220_1133_1_374 (ec5220_1133_1_638 q p ec5220_1133_1_69 ec5220_1133_1_198 (nat_lit 425) (ec5220_1133_1_614 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 237768)) (ec5220_1133_1_888 q p))) (ec5220_1133_1_642 q p (ec5220_1133_1_41 q p) ec5220_1133_1_314 (nat_lit 32) (ec5220_1133_1_632 q p ec5220_1133_1_47 (ec5220_1133_1_41 q p) (ec5220_1133_1_525 q p) (ec5220_1133_1_619 q p))) (ec5220_1133_1_1004 q p)

private theorem ec5220_1133_1_1008 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_624 q p) (Nat.add ec5220_1133_1_271 ec5220_1133_1_378) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec5220_1133_1_624 q p) ec5220_1133_1_126 (ec5220_1133_1_92 q p) ec5220_1133_1_271 ec5220_1133_1_378 (ec5220_1133_1_639 q p ec5220_1133_1_69 ec5220_1133_1_189 (nat_lit 425) (ec5220_1133_1_633 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 696596)) (ec5220_1133_1_890 q p))) (ec5220_1133_1_644 q p (ec5220_1133_1_41 q p) ec5220_1133_1_312 (nat_lit 32) (ec5220_1133_1_627 q p ec5220_1133_1_67 (ec5220_1133_1_41 q p) (ec5220_1133_1_523 q p) (ec5220_1133_1_615 q p))) (ec5220_1133_1_1004 q p)

private theorem ec5220_1133_1_1009 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_567 q p) (ec5220_1133_1_473 q p)) ec5220_1133_1_778 → @Eq Real (ec5220_1133_1_709 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_567 q p) (ec5220_1133_1_473 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_631 ec5220_1133_1_778) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_953 q p (ec5220_1133_1_709 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_567 q p) (ec5220_1133_1_473 q p)) ec5220_1133_1_631 ec5220_1133_1_778 (ec5220_1133_1_1003 q p)

private theorem ec5220_1133_1_1010 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_617 q p) (Nat.mul (Nat.succ (nat_lit 249)) ec5220_1133_1_464) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_645 q p ec5220_1133_1_464 Bool.false (nat_lit 249) (ec5220_1133_1_1006 q p)

private theorem ec5220_1133_1_1011 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_625 q p) (Nat.mul (Nat.succ (nat_lit 129)) ec5220_1133_1_463) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_641 q p ec5220_1133_1_463 Bool.false (nat_lit 129) (ec5220_1133_1_1007 q p)

private theorem ec5220_1133_1_1012 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_624 q p) (Nat.mul (Nat.succ (nat_lit 380)) ec5220_1133_1_455) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_646 q p ec5220_1133_1_455 Bool.false (nat_lit 380) (ec5220_1133_1_1008 q p)

private theorem ec5220_1133_1_1013 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) ec5220_1133_1_37 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_518 ec5220_1133_1_396) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_952 q p ec5220_1133_1_396 ec5220_1133_1_37 (ec5220_1133_1_919 q p) (ec5220_1133_1_1002 q p)

private theorem ec5220_1133_1_1014 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec5220_1133_1_37) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_518 ec5220_1133_1_396) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_950 q p ec5220_1133_1_396 ec5220_1133_1_37 (ec5220_1133_1_919 q p) (ec5220_1133_1_1002 q p)

private theorem ec5220_1133_1_1015 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p) ec5220_1133_1_396 (ec5220_1133_1_919 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_949 q p ec5220_1133_1_396 ec5220_1133_1_37 (ec5220_1133_1_919 q p) (ec5220_1133_1_1002 q p)

private theorem ec5220_1133_1_1016 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_624 q p) ec5220_1133_1_489 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_624 q p) (Nat.add ec5220_1133_1_481 ec5220_1133_1_489) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec5220_1133_1_624 q p) ec5220_1133_1_481 ec5220_1133_1_489 Bool.false Bool.false (ec5220_1133_1_1012 q p)

private theorem ec5220_1133_1_1017 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_625 q p) ec5220_1133_1_483 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_625 q p) (Nat.add ec5220_1133_1_491 ec5220_1133_1_483) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec5220_1133_1_625 q p) ec5220_1133_1_491 ec5220_1133_1_483 Bool.false Bool.false (ec5220_1133_1_1011 q p)

private theorem ec5220_1133_1_1018 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_617 q p) ec5220_1133_1_488 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_617 q p) (Nat.add ec5220_1133_1_486 ec5220_1133_1_488) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec5220_1133_1_617 q p) ec5220_1133_1_486 ec5220_1133_1_488 Bool.false Bool.false (ec5220_1133_1_1010 q p)

private theorem ec5220_1133_1_1019 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_617 q p) (Nat.add ec5220_1133_1_486 ec5220_1133_1_488) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1018 q p (ec5220_1133_1_645 q p ec5220_1133_1_452 Bool.false (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec5220_1133_1_617 q p) (ec5220_1133_1_114 q p) (ec5220_1133_1_415 q p) ec5220_1133_1_360 ec5220_1133_1_242 (ec5220_1133_1_643 q p (ec5220_1133_1_41 q p) ec5220_1133_1_323 (nat_lit 250) (ec5220_1133_1_616 q p ec5220_1133_1_49 (ec5220_1133_1_41 q p) (ec5220_1133_1_521 q p) (ec5220_1133_1_620 q p))) (ec5220_1133_1_628 q p ec5220_1133_1_25 (ec5220_1133_1_415 q p) ec5220_1133_1_286 (ec5220_1133_1_835 q p)) (ec5220_1133_1_355 q p)))

private theorem ec5220_1133_1_1020 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_624 q p) (Nat.add ec5220_1133_1_481 ec5220_1133_1_489) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1016 q p (ec5220_1133_1_646 q p ec5220_1133_1_466 Bool.false (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec5220_1133_1_624 q p) (ec5220_1133_1_103 q p) (ec5220_1133_1_416 q p) ec5220_1133_1_376 ec5220_1133_1_278 (ec5220_1133_1_639 q p (ec5220_1133_1_41 q p) ec5220_1133_1_343 (nat_lit 381) (ec5220_1133_1_633 q p ec5220_1133_1_67 (ec5220_1133_1_41 q p) (ec5220_1133_1_523 q p) (ec5220_1133_1_615 q p))) (ec5220_1133_1_627 q p ec5220_1133_1_17 (ec5220_1133_1_416 q p) ec5220_1133_1_250 (ec5220_1133_1_833 q p)) (ec5220_1133_1_357 q p)))

private theorem ec5220_1133_1_1021 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_625 q p) (Nat.add ec5220_1133_1_491 ec5220_1133_1_483) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1017 q p (ec5220_1133_1_641 q p ec5220_1133_1_453 Bool.false (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec5220_1133_1_625 q p) (ec5220_1133_1_109 q p) (ec5220_1133_1_417 q p) ec5220_1133_1_370 ec5220_1133_1_248 (ec5220_1133_1_638 q p (ec5220_1133_1_41 q p) ec5220_1133_1_334 (nat_lit 130) (ec5220_1133_1_614 q p ec5220_1133_1_47 (ec5220_1133_1_41 q p) (ec5220_1133_1_525 q p) (ec5220_1133_1_619 q p))) (ec5220_1133_1_632 q p ec5220_1133_1_6 (ec5220_1133_1_417 q p) ec5220_1133_1_276 (ec5220_1133_1_834 q p)) (ec5220_1133_1_356 q p)))

private theorem ec5220_1133_1_1022 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec5220_1133_1_445 q p) (ec5220_1133_1_426 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_666 ec5220_1133_1_654) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_957 q p (ec5220_1133_1_426 q p) (ec5220_1133_1_445 q p) ec5220_1133_1_666 ec5220_1133_1_654 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec5220_1133_1_951 q p) (ec5220_1133_1_415 q p) ec5220_1133_1_666 (ec5220_1133_1_952 q p ec5220_1133_1_506 (ec5220_1133_1_415 q p) (ec5220_1133_1_941 q p) (ec5220_1133_1_977 q p))) (ec5220_1133_1_983 q p)

private theorem ec5220_1133_1_1023 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_666 ec5220_1133_1_654) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1022 q p (ec5220_1133_1_419 q p)

private theorem ec5220_1133_1_1024 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec5220_1133_1_37)) (Nat.mul (nat_lit 4) ec5220_1133_1_609) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_958 q p ec5220_1133_1_37 ec5220_1133_1_609 (nat_lit 4) (ec5220_1133_1_1014 q p)

private theorem ec5220_1133_1_1025 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec5220_1133_1_37) (Nat.mul (nat_lit 256) ec5220_1133_1_607) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_960 q p ec5220_1133_1_37 ec5220_1133_1_607 (nat_lit 256) (ec5220_1133_1_1013 q p)

private theorem ec5220_1133_1_1026 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p) ec5220_1133_1_391 (ec5220_1133_1_915 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_949 q p ec5220_1133_1_391 (ec5220_1133_1_41 q p) (ec5220_1133_1_915 q p) (ec5220_1133_1_1015 q p)

private theorem ec5220_1133_1_1027 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec5220_1133_1_41 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_518 ec5220_1133_1_391) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_950 q p ec5220_1133_1_391 (ec5220_1133_1_41 q p) (ec5220_1133_1_915 q p) (ec5220_1133_1_1015 q p)

private theorem ec5220_1133_1_1028 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) (ec5220_1133_1_41 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_518 ec5220_1133_1_391) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_952 q p ec5220_1133_1_391 (ec5220_1133_1_41 q p) (ec5220_1133_1_915 q p) (ec5220_1133_1_1015 q p)

private theorem ec5220_1133_1_1029 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec5220_1133_1_160 (ec5220_1133_1_434 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 237768) ec5220_1133_1_87 (ec5220_1133_1_574 q p) (Nat.add ec5220_1133_1_491 ec5220_1133_1_483) ec5220_1133_1_160 (ec5220_1133_1_434 q p) (Nat.mul (nat_lit 27625) ec5220_1133_1_180) (Nat.mul (nat_lit 16) ec5220_1133_1_244) (ec5220_1133_1_642 q p ec5220_1133_1_69 ec5220_1133_1_180 (nat_lit 27625) (ec5220_1133_1_632 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 237768)) (ec5220_1133_1_888 q p))) (ec5220_1133_1_638 q p (ec5220_1133_1_417 q p) ec5220_1133_1_244 (nat_lit 16) (ec5220_1133_1_614 q p ec5220_1133_1_6 (ec5220_1133_1_417 q p) ec5220_1133_1_276 (ec5220_1133_1_834 q p))) (nat_lit 1) (@Eq.refl Bool Bool.true) Bool.false (ec5220_1133_1_1021 q p)

private theorem ec5220_1133_1_1030 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec5220_1133_1_158 (ec5220_1133_1_432 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 696596) ec5220_1133_1_89 (ec5220_1133_1_571 q p) (Nat.add ec5220_1133_1_481 ec5220_1133_1_489) ec5220_1133_1_158 (ec5220_1133_1_432 q p) (Nat.mul (nat_lit 161925) ec5220_1133_1_214) (Nat.mul (nat_lit 32) ec5220_1133_1_241) (ec5220_1133_1_644 q p ec5220_1133_1_69 ec5220_1133_1_214 (nat_lit 161925) (ec5220_1133_1_627 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 696596)) (ec5220_1133_1_890 q p))) (ec5220_1133_1_639 q p (ec5220_1133_1_416 q p) ec5220_1133_1_241 (nat_lit 32) (ec5220_1133_1_633 q p ec5220_1133_1_17 (ec5220_1133_1_416 q p) ec5220_1133_1_250 (ec5220_1133_1_833 q p))) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec5220_1133_1_1020 q p)

private theorem ec5220_1133_1_1031 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec5220_1133_1_147 (ec5220_1133_1_430 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 457128) ec5220_1133_1_119 (ec5220_1133_1_575 q p) (Nat.add ec5220_1133_1_486 ec5220_1133_1_488) ec5220_1133_1_147 (ec5220_1133_1_430 q p) (Nat.mul (nat_lit 53125) ec5220_1133_1_169) (Nat.mul (nat_lit 16) ec5220_1133_1_249) (ec5220_1133_1_647 q p ec5220_1133_1_69 ec5220_1133_1_169 (nat_lit 53125) (ec5220_1133_1_628 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 457128)) (ec5220_1133_1_889 q p))) (ec5220_1133_1_643 q p (ec5220_1133_1_415 q p) ec5220_1133_1_249 (nat_lit 16) (ec5220_1133_1_616 q p ec5220_1133_1_25 (ec5220_1133_1_415 q p) ec5220_1133_1_286 (ec5220_1133_1_835 q p))) (nat_lit 1) (@Eq.refl Bool Bool.true) Bool.false (ec5220_1133_1_1019 q p)

private theorem ec5220_1133_1_1032 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.mul (Nat.succ (nat_lit 63)) ec5220_1133_1_797) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_955 q p ec5220_1133_1_797 Bool.false (nat_lit 63) (ec5220_1133_1_1023 q p)

private theorem ec5220_1133_1_1033 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) ec5220_1133_1_35 ec5220_1133_1_578 → @Eq Real ec5220_1133_1_35 ec5220_1133_1_77 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_634 ec5220_1133_1_578) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_957 q p ec5220_1133_1_77 ec5220_1133_1_35 ec5220_1133_1_634 ec5220_1133_1_578 (ec5220_1133_1_1024 q p)

private theorem ec5220_1133_1_1034 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 250) (ec5220_1133_1_41 q p)) (Nat.mul (nat_lit 250) ec5220_1133_1_587) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_963 q p (nat_lit 250) (ec5220_1133_1_1028 q p)

private theorem ec5220_1133_1_1035 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 130) (ec5220_1133_1_41 q p)) (Nat.mul (nat_lit 130) ec5220_1133_1_587) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_963 q p (nat_lit 130) (ec5220_1133_1_1028 q p)

private theorem ec5220_1133_1_1036 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 381) (ec5220_1133_1_41 q p))) (Nat.mul (nat_lit 381) ec5220_1133_1_586) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_958 q p (ec5220_1133_1_41 q p) ec5220_1133_1_586 (nat_lit 381) (ec5220_1133_1_1027 q p)

private theorem ec5220_1133_1_1037 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_679 q p) (Nat.add ec5220_1133_1_265 ec5220_1133_1_361) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec5220_1133_1_679 q p) ec5220_1133_1_158 (ec5220_1133_1_432 q p) ec5220_1133_1_265 ec5220_1133_1_361 (ec5220_1133_1_686 q p ec5220_1133_1_69 ec5220_1133_1_208 (nat_lit 161925) (ec5220_1133_1_676 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 42456055936)) (ec5220_1133_1_898 q p))) (ec5220_1133_1_688 q p (ec5220_1133_1_416 q p) ec5220_1133_1_316 (nat_lit 32) (ec5220_1133_1_674 q p ec5220_1133_1_45 (ec5220_1133_1_416 q p) (ec5220_1133_1_515 q p) (ec5220_1133_1_673 q p))) (ec5220_1133_1_1030 q p)

private theorem ec5220_1133_1_1038 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_701 q p) (Nat.add ec5220_1133_1_233 ec5220_1133_1_367) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec5220_1133_1_701 q p) ec5220_1133_1_147 (ec5220_1133_1_430 q p) ec5220_1133_1_233 ec5220_1133_1_367 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec5220_1133_1_701 q p) ec5220_1133_1_69 ec5220_1133_1_216 (nat_lit 53125) (ec5220_1133_1_705 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 212628)) (ec5220_1133_1_902 q p))) (ec5220_1133_1_708 q p (ec5220_1133_1_415 q p) ec5220_1133_1_318 (nat_lit 16) (ec5220_1133_1_702 q p ec5220_1133_1_54 (ec5220_1133_1_415 q p) (ec5220_1133_1_542 q p) (ec5220_1133_1_704 q p))) (ec5220_1133_1_1031 q p)

private theorem ec5220_1133_1_1039 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_679 q p) (Nat.mul (Nat.succ (nat_lit 65535)) ec5220_1133_1_459) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_692 q p ec5220_1133_1_459 Bool.false (nat_lit 65535) (ec5220_1133_1_1037 q p)

private theorem ec5220_1133_1_1040 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_701 q p) ec5220_1133_1_472 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_701 q p) (Nat.add ec5220_1133_1_461 ec5220_1133_1_472) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec5220_1133_1_701 q p) ec5220_1133_1_461 ec5220_1133_1_472 Bool.false Bool.false (ec5220_1133_1_1038 q p)

private theorem ec5220_1133_1_1041 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_679 q p) ec5220_1133_1_546 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_679 q p) (Nat.add ec5220_1133_1_487 ec5220_1133_1_546) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec5220_1133_1_679 q p) ec5220_1133_1_487 ec5220_1133_1_546 Bool.false Bool.true (ec5220_1133_1_1039 q p)

private theorem ec5220_1133_1_1042 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) (ec5220_1133_1_416 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_518 ec5220_1133_1_363) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_952 q p ec5220_1133_1_363 (ec5220_1133_1_416 q p) (ec5220_1133_1_910 q p) (ec5220_1133_1_1026 q p)

private theorem ec5220_1133_1_1043 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p) ec5220_1133_1_363 (ec5220_1133_1_910 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_949 q p ec5220_1133_1_363 (ec5220_1133_1_416 q p) (ec5220_1133_1_910 q p) (ec5220_1133_1_1026 q p)

private theorem ec5220_1133_1_1044 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec5220_1133_1_416 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_518 ec5220_1133_1_363) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_950 q p ec5220_1133_1_363 (ec5220_1133_1_416 q p) (ec5220_1133_1_910 q p) (ec5220_1133_1_1026 q p)

private theorem ec5220_1133_1_1045 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) ec5220_1133_1_885 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_805 ec5220_1133_1_885) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_954 q p ec5220_1133_1_805 ec5220_1133_1_885 Bool.false Bool.false (ec5220_1133_1_1032 q p)

private theorem ec5220_1133_1_1046 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_701 q p) (Nat.add ec5220_1133_1_461 ec5220_1133_1_472) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1040 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec5220_1133_1_701 q p) ec5220_1133_1_437 Bool.false (nat_lit 15) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec5220_1133_1_701 q p) (ec5220_1133_1_445 q p) (ec5220_1133_1_426 q p) ec5220_1133_1_231 ec5220_1133_1_328 (ec5220_1133_1_705 q p ec5220_1133_1_30 (ec5220_1133_1_445 q p) ec5220_1133_1_295 (ec5220_1133_1_868 q p)) (ec5220_1133_1_705 q p ec5220_1133_1_54 (ec5220_1133_1_415 q p) (ec5220_1133_1_542 q p) (ec5220_1133_1_704 q p)) (ec5220_1133_1_419 q p)))

private theorem ec5220_1133_1_1047 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (ec5220_1133_1_416 q p) ec5220_1133_1_584 → @Eq Real (ec5220_1133_1_416 q p) (ec5220_1133_1_103 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_603 ec5220_1133_1_584) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_957 q p (ec5220_1133_1_103 q p) (ec5220_1133_1_416 q p) ec5220_1133_1_603 ec5220_1133_1_584 (ec5220_1133_1_1036 q p)

private theorem ec5220_1133_1_1048 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_811 q p) (Nat.add ec5220_1133_1_342 ec5220_1133_1_384) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_817 q p ec5220_1133_1_160 (ec5220_1133_1_434 q p) ec5220_1133_1_342 ec5220_1133_1_384 (ec5220_1133_1_832 q p (nat_lit 27625) (ec5220_1133_1_946 q p)) (ec5220_1133_1_819 q p (ec5220_1133_1_417 q p) ec5220_1133_1_380 (nat_lit 16) (ec5220_1133_1_816 q p ec5220_1133_1_57 (ec5220_1133_1_417 q p) (ec5220_1133_1_552 q p) (ec5220_1133_1_916 q p))) (ec5220_1133_1_1029 q p)

private theorem ec5220_1133_1_1049 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_811 q p) (Nat.mul (Nat.succ (nat_lit 15)) ec5220_1133_1_498) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_821 q p ec5220_1133_1_498 Bool.false (nat_lit 15) (ec5220_1133_1_1048 q p)

private theorem ec5220_1133_1_1050 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (ec5220_1133_1_745 q p) ec5220_1133_1_538 → @LT.lt Real Real.instLT (ec5220_1133_1_416 q p) (ec5220_1133_1_745 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_583 ec5220_1133_1_538) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_956 q p (ec5220_1133_1_416 q p) (ec5220_1133_1_745 q p) ec5220_1133_1_583 ec5220_1133_1_538 (ec5220_1133_1_1044 q p)

private theorem ec5220_1133_1_1051 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_811 q p) ec5220_1133_1_572 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_811 q p) (Nat.add ec5220_1133_1_509 ec5220_1133_1_572) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_818 q p ec5220_1133_1_509 ec5220_1133_1_572 Bool.false Bool.false (ec5220_1133_1_1049 q p)

private theorem ec5220_1133_1_1052 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p) ec5220_1133_1_315 (ec5220_1133_1_905 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_949 q p ec5220_1133_1_315 ec5220_1133_1_35 (ec5220_1133_1_905 q p) (ec5220_1133_1_1043 q p)

private theorem ec5220_1133_1_1053 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec5220_1133_1_35) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_518 ec5220_1133_1_315) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_950 q p ec5220_1133_1_315 ec5220_1133_1_35 (ec5220_1133_1_905 q p) (ec5220_1133_1_1043 q p)

private theorem ec5220_1133_1_1054 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) ec5220_1133_1_35 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_518 ec5220_1133_1_315) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_952 q p ec5220_1133_1_315 ec5220_1133_1_35 (ec5220_1133_1_905 q p) (ec5220_1133_1_1043 q p)

private theorem ec5220_1133_1_1055 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (ec5220_1133_1_458 q p) ec5220_1133_1_205 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_166 (ec5220_1133_1_664 q p) (Nat.add ec5220_1133_1_461 ec5220_1133_1_472) (ec5220_1133_1_458 q p) ec5220_1133_1_205 (Nat.mul (nat_lit 16) ec5220_1133_1_291) ec5220_1133_1_252 (ec5220_1133_1_708 q p (ec5220_1133_1_445 q p) ec5220_1133_1_291 (nat_lit 16) (ec5220_1133_1_702 q p ec5220_1133_1_30 (ec5220_1133_1_445 q p) ec5220_1133_1_295 (ec5220_1133_1_868 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec5220_1133_1_701 q p) ec5220_1133_1_147 ec5220_1133_1_252 (ec5220_1133_1_708 q p ec5220_1133_1_69 ec5220_1133_1_207 (nat_lit 53125) (ec5220_1133_1_702 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 212628)) (ec5220_1133_1_902 q p)))) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec5220_1133_1_1046 q p)

private theorem ec5220_1133_1_1056 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec5220_1133_1_520 (ec5220_1133_1_41 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_671 ec5220_1133_1_587) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_959 q p ec5220_1133_1_520 (ec5220_1133_1_41 q p) ec5220_1133_1_671 ec5220_1133_1_587 (ec5220_1133_1_950 q p ec5220_1133_1_514 ec5220_1133_1_520 (ec5220_1133_1_942 q p) (ec5220_1133_1_948 q p)) (ec5220_1133_1_1028 q p)

private theorem ec5220_1133_1_1057 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p) ec5220_1133_1_290 (ec5220_1133_1_903 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_949 q p ec5220_1133_1_290 ec5220_1133_1_34 (ec5220_1133_1_903 q p) (ec5220_1133_1_1052 q p)

private theorem ec5220_1133_1_1058 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec5220_1133_1_34) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_518 ec5220_1133_1_290) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_950 q p ec5220_1133_1_290 ec5220_1133_1_34 (ec5220_1133_1_903 q p) (ec5220_1133_1_1052 q p)

private theorem ec5220_1133_1_1059 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) ec5220_1133_1_34 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_518 ec5220_1133_1_290) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_952 q p ec5220_1133_1_290 ec5220_1133_1_34 (ec5220_1133_1_903 q p) (ec5220_1133_1_1052 q p)

private theorem ec5220_1133_1_1060 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_719 q p) (Nat.add ec5220_1133_1_364 ec5220_1133_1_233) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec5220_1133_1_719 q p) (ec5220_1133_1_458 q p) ec5220_1133_1_205 ec5220_1133_1_364 ec5220_1133_1_233 (ec5220_1133_1_724 q p (ec5220_1133_1_445 q p) ec5220_1133_1_328 (nat_lit 16) (ec5220_1133_1_721 q p ec5220_1133_1_54 (ec5220_1133_1_445 q p) (ec5220_1133_1_550 q p) (ec5220_1133_1_720 q p))) (ec5220_1133_1_724 q p ec5220_1133_1_69 ec5220_1133_1_216 (nat_lit 53125) (ec5220_1133_1_721 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 212628)) (ec5220_1133_1_906 q p))) (ec5220_1133_1_1055 q p)

private theorem ec5220_1133_1_1061 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_679 q p) (Nat.add ec5220_1133_1_487 ec5220_1133_1_546) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1041 q p (ec5220_1133_1_692 q p ec5220_1133_1_529 Bool.true (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec5220_1133_1_679 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec5220_1133_1_416 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_404 q p) ec5220_1133_1_145) ec5220_1133_1_372 ec5220_1133_1_427 (ec5220_1133_1_686 q p (ec5220_1133_1_416 q p) ec5220_1133_1_322 (nat_lit 65536) (ec5220_1133_1_676 q p ec5220_1133_1_45 (ec5220_1133_1_416 q p) (ec5220_1133_1_515 q p) (ec5220_1133_1_673 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec5220_1133_1_679 q p) (ec5220_1133_1_404 q p) ec5220_1133_1_145 ec5220_1133_1_234 ec5220_1133_1_283 (ec5220_1133_1_674 q p ec5220_1133_1_16 (ec5220_1133_1_404 q p) ec5220_1133_1_274 (ec5220_1133_1_855 q p)) (ec5220_1133_1_731 q p (nat_lit 1048576) (ec5220_1133_1_913 q p))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.true (ec5220_1133_1_404 q p)).2.1 ((ec5220_1133_1_345 q p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec5220_1133_1_14 q p) (ec5220_1133_1_972 q p))))))

private theorem ec5220_1133_1_1062 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_719 q p) ec5220_1133_1_471 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_719 q p) (Nat.add ec5220_1133_1_469 ec5220_1133_1_471) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec5220_1133_1_719 q p) ec5220_1133_1_469 ec5220_1133_1_471 Bool.false Bool.false (ec5220_1133_1_1060 q p)

private theorem ec5220_1133_1_1063 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec5220_1133_1_473 q p) (ec5220_1133_1_449 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_651 ec5220_1133_1_655) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_994 q p (ec5220_1133_1_984 q p)

private theorem ec5220_1133_1_1064 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) ec5220_1133_1_520 ec5220_1133_1_669 → @Eq Real ec5220_1133_1_520 ec5220_1133_1_34 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_570 ec5220_1133_1_669) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_957 q p ec5220_1133_1_34 ec5220_1133_1_520 ec5220_1133_1_570 ec5220_1133_1_669 (ec5220_1133_1_1058 q p)

private theorem ec5220_1133_1_1065 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_651 ec5220_1133_1_655) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1063 q p (ec5220_1133_1_447 q p)

private theorem ec5220_1133_1_1066 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) (ec5220_1133_1_730 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_518 ec5220_1133_1_177) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_952 q p ec5220_1133_1_177 (ec5220_1133_1_730 q p) (ec5220_1133_1_886 q p) (ec5220_1133_1_1057 q p)

private theorem ec5220_1133_1_1067 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec5220_1133_1_730 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_518 ec5220_1133_1_177) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_950 q p ec5220_1133_1_177 (ec5220_1133_1_730 q p) (ec5220_1133_1_886 q p) (ec5220_1133_1_1057 q p)

private theorem ec5220_1133_1_1068 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p) ec5220_1133_1_177 (ec5220_1133_1_886 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_949 q p ec5220_1133_1_177 (ec5220_1133_1_730 q p) (ec5220_1133_1_886 q p) (ec5220_1133_1_1057 q p)

private theorem ec5220_1133_1_1069 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT ec5220_1133_1_137 (ec5220_1133_1_404 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 42456055936) ec5220_1133_1_101 (ec5220_1133_1_656 q p) (Nat.add ec5220_1133_1_487 ec5220_1133_1_546) ec5220_1133_1_137 (ec5220_1133_1_404 q p) (Nat.mul (nat_lit 330573824) ec5220_1133_1_185) (ec5220_1133_1_157 ec5220_1133_1_16) (ec5220_1133_1_731 q p (nat_lit 330573824) (ec5220_1133_1_913 q p)) (ec5220_1133_1_676 q p ec5220_1133_1_16 (ec5220_1133_1_404 q p) ec5220_1133_1_274 (ec5220_1133_1_855 q p)) (nat_lit 31) (@Eq.refl Bool Bool.true) (ec5220_1133_1_1061 q p)

private theorem ec5220_1133_1_1070 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (ec5220_1133_1_404 q p) (ec5220_1133_1_742 q p) → @LT.lt Real Real.instLT ec5220_1133_1_137 (ec5220_1133_1_742 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW ec5220_1133_1_137 (ec5220_1133_1_404 q p) (ec5220_1133_1_742 q p) (ec5220_1133_1_1069 q p)

private theorem ec5220_1133_1_1071 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_719 q p) (Nat.add ec5220_1133_1_469 ec5220_1133_1_471) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1062 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec5220_1133_1_719 q p) ec5220_1133_1_438 Bool.false (nat_lit 15) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec5220_1133_1_719 q p) (ec5220_1133_1_449 q p) (ec5220_1133_1_473 q p) ec5220_1133_1_318 ec5220_1133_1_291 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec5220_1133_1_719 q p) (ec5220_1133_1_445 q p) ec5220_1133_1_318 (ec5220_1133_1_722 q p ec5220_1133_1_54 (ec5220_1133_1_445 q p) (ec5220_1133_1_550 q p) (ec5220_1133_1_720 q p))) (ec5220_1133_1_722 q p ec5220_1133_1_30 (ec5220_1133_1_473 q p) ec5220_1133_1_295 (ec5220_1133_1_884 q p)) (ec5220_1133_1_447 q p)))

private theorem ec5220_1133_1_1072 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_671 ec5220_1133_1_587) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1056 q p (ec5220_1133_1_971 q p)

private theorem ec5220_1133_1_1073 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.mul (Nat.succ (nat_lit 63)) ec5220_1133_1_781) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_955 q p ec5220_1133_1_781 Bool.false (nat_lit 63) (ec5220_1133_1_1065 q p)

private theorem ec5220_1133_1_1074 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) ec5220_1133_1_422 ec5220_1133_1_553 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_730 q p) ec5220_1133_1_422) (Nat.add ec5220_1133_1_560 ec5220_1133_1_553) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_961 q p (ec5220_1133_1_730 q p) ec5220_1133_1_422 ec5220_1133_1_560 ec5220_1133_1_553 (ec5220_1133_1_1066 q p)

private theorem ec5220_1133_1_1075 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) (ec5220_1133_1_735 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_518 ec5220_1133_1_108) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_952 q p ec5220_1133_1_108 (ec5220_1133_1_735 q p) (ec5220_1133_1_812 q p) (ec5220_1133_1_1068 q p)

private theorem ec5220_1133_1_1076 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p) ec5220_1133_1_108 (ec5220_1133_1_812 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_949 q p ec5220_1133_1_108 (ec5220_1133_1_735 q p) (ec5220_1133_1_812 q p) (ec5220_1133_1_1068 q p)

private theorem ec5220_1133_1_1077 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec5220_1133_1_735 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_518 ec5220_1133_1_108) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_950 q p ec5220_1133_1_108 (ec5220_1133_1_735 q p) (ec5220_1133_1_812 q p) (ec5220_1133_1_1068 q p)

private theorem ec5220_1133_1_1078 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (ec5220_1133_1_709 q p) ec5220_1133_1_622 → @Eq Real (ec5220_1133_1_730 q p) (ec5220_1133_1_709 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_561 ec5220_1133_1_622) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_953 q p (ec5220_1133_1_730 q p) (ec5220_1133_1_709 q p) ec5220_1133_1_561 ec5220_1133_1_622 (ec5220_1133_1_1067 q p)

private theorem ec5220_1133_1_1079 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.mul (Nat.succ (nat_lit 63)) ec5220_1133_1_782) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_955 q p ec5220_1133_1_782 Bool.false (nat_lit 63) (ec5220_1133_1_1072 q p)

private theorem ec5220_1133_1_1080 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec5220_1133_1_147 (ec5220_1133_1_492 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_166 (ec5220_1133_1_697 q p) (Nat.add ec5220_1133_1_469 ec5220_1133_1_471) ec5220_1133_1_147 (ec5220_1133_1_492 q p) ec5220_1133_1_252 (Nat.mul (nat_lit 16) ec5220_1133_1_231) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec5220_1133_1_719 q p) ec5220_1133_1_69 ec5220_1133_1_207 (nat_lit 53125) (ec5220_1133_1_722 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 212628)) (ec5220_1133_1_906 q p))) (ec5220_1133_1_724 q p (ec5220_1133_1_473 q p) ec5220_1133_1_231 (nat_lit 16) (ec5220_1133_1_721 q p ec5220_1133_1_30 (ec5220_1133_1_473 q p) ec5220_1133_1_295 (ec5220_1133_1_884 q p))) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec5220_1133_1_1071 q p)

private theorem ec5220_1133_1_1081 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec5220_1133_1_415 q p) (ec5220_1133_1_114 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_668 ec5220_1133_1_608) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_953 q p (ec5220_1133_1_415 q p) (ec5220_1133_1_114 q p) ec5220_1133_1_668 ec5220_1133_1_608 (ec5220_1133_1_950 q p ec5220_1133_1_506 (ec5220_1133_1_415 q p) (ec5220_1133_1_941 q p) (ec5220_1133_1_977 q p)) (ec5220_1133_1_1034 q p)

private theorem ec5220_1133_1_1082 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_668 ec5220_1133_1_608) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1081 q p (ec5220_1133_1_355 q p)

private theorem ec5220_1133_1_1083 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) ec5220_1133_1_780 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_794 ec5220_1133_1_780) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_954 q p ec5220_1133_1_794 ec5220_1133_1_780 Bool.false Bool.false (ec5220_1133_1_1073 q p)

private theorem ec5220_1133_1_1084 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec5220_1133_1_411) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_518 ec5220_1133_1_59) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_950 q p ec5220_1133_1_59 ec5220_1133_1_411 (ec5220_1133_1_773 q p) (ec5220_1133_1_1076 q p)

private theorem ec5220_1133_1_1085 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) ec5220_1133_1_411 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_518 ec5220_1133_1_59) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_952 q p ec5220_1133_1_59 ec5220_1133_1_411 (ec5220_1133_1_773 q p) (ec5220_1133_1_1076 q p)

private theorem ec5220_1133_1_1086 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p) ec5220_1133_1_59 (ec5220_1133_1_773 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_949 q p ec5220_1133_1_59 ec5220_1133_1_411 (ec5220_1133_1_773 q p) (ec5220_1133_1_1076 q p)

private theorem ec5220_1133_1_1087 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) ec5220_1133_1_422 ec5220_1133_1_553 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_735 q p) ec5220_1133_1_422) (Nat.add ec5220_1133_1_556 ec5220_1133_1_553) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_961 q p (ec5220_1133_1_735 q p) ec5220_1133_1_422 ec5220_1133_1_556 ec5220_1133_1_553 (ec5220_1133_1_1075 q p)

private theorem ec5220_1133_1_1088 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_730 q p) ec5220_1133_1_422) ec5220_1133_1_737 → @LT.lt Real Real.instLT (ec5220_1133_1_735 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_730 q p) ec5220_1133_1_422) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_557 ec5220_1133_1_737) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_956 q p (ec5220_1133_1_735 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_730 q p) ec5220_1133_1_422) ec5220_1133_1_557 ec5220_1133_1_737 (ec5220_1133_1_1077 q p)

private theorem ec5220_1133_1_1089 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.mul (Nat.succ (nat_lit 63)) ec5220_1133_1_783) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_955 q p ec5220_1133_1_783 Bool.false (nat_lit 63) (ec5220_1133_1_1082 q p)

private theorem ec5220_1133_1_1090 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec5220_1133_1_520 ec5220_1133_1_34 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_570 ec5220_1133_1_669) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1064 q p (ec5220_1133_1_952 q p ec5220_1133_1_514 ec5220_1133_1_520 (ec5220_1133_1_942 q p) (ec5220_1133_1_948 q p))

private theorem ec5220_1133_1_1091 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_570 ec5220_1133_1_669) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1090 q p ec5220_1133_1_665

private theorem ec5220_1133_1_1092 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_567 q p) (ec5220_1133_1_473 q p)) (Nat.add ec5220_1133_1_648 ec5220_1133_1_652) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_999 q p (ec5220_1133_1_989 q p)

private theorem ec5220_1133_1_1093 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_811 q p) (Nat.add ec5220_1133_1_509 ec5220_1133_1_572) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1051 q p (ec5220_1133_1_821 q p ec5220_1133_1_563 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec5220_1133_1_811 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_473 q p) (ec5220_1133_1_417 q p)) (ec5220_1133_1_594 q p) ec5220_1133_1_476 ec5220_1133_1_390 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec5220_1133_1_811 q p) (ec5220_1133_1_473 q p) (ec5220_1133_1_417 q p) ec5220_1133_1_309 ec5220_1133_1_381 (ec5220_1133_1_814 q p ec5220_1133_1_1 (ec5220_1133_1_473 q p) ec5220_1133_1_293 (ec5220_1133_1_926 q p)) (ec5220_1133_1_814 q p ec5220_1133_1_57 (ec5220_1133_1_417 q p) (ec5220_1133_1_552 q p) (ec5220_1133_1_916 q p))) (ec5220_1133_1_816 q p ec5220_1133_1_106 (ec5220_1133_1_594 q p) (ec5220_1133_1_670 q p) (ec5220_1133_1_815 q p)) ((ec5220_1133_1_573 q p).2.2.2.2.2.2.1 ((ec5220_1133_1_565 q p).1 (ec5220_1133_1_974 q p) (ec5220_1133_1_973 q p)))))

private theorem ec5220_1133_1_1094 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec5220_1133_1_411)) (Nat.mul (nat_lit 594) ec5220_1133_1_548) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_958 q p ec5220_1133_1_411 ec5220_1133_1_548 (nat_lit 594) (ec5220_1133_1_1084 q p)

private theorem ec5220_1133_1_1095 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec5220_1133_1_411) (Nat.mul (nat_lit 1) ec5220_1133_1_547) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_960 q p ec5220_1133_1_411 ec5220_1133_1_547 (nat_lit 1) (ec5220_1133_1_1085 q p)

private theorem ec5220_1133_1_1096 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p) ec5220_1133_1_10 ec5220_1133_1_258 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_949 q p ec5220_1133_1_10 (ec5220_1133_1_745 q p) ec5220_1133_1_258 (ec5220_1133_1_1086 q p)

private theorem ec5220_1133_1_1097 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec5220_1133_1_745 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_518 ec5220_1133_1_10) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_950 q p ec5220_1133_1_10 (ec5220_1133_1_745 q p) ec5220_1133_1_258 (ec5220_1133_1_1086 q p)

private theorem ec5220_1133_1_1098 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) (ec5220_1133_1_745 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_518 ec5220_1133_1_10) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_952 q p ec5220_1133_1_10 (ec5220_1133_1_745 q p) ec5220_1133_1_258 (ec5220_1133_1_1086 q p)

private theorem ec5220_1133_1_1099 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) ec5220_1133_1_36 ec5220_1133_1_662 → @Eq Real ec5220_1133_1_36 ec5220_1133_1_411 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_548 ec5220_1133_1_662) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_957 q p ec5220_1133_1_411 ec5220_1133_1_36 ec5220_1133_1_548 ec5220_1133_1_662 (ec5220_1133_1_1084 q p)

private theorem ec5220_1133_1_1100 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_811 q p) (Nat.add ec5220_1133_1_336 ec5220_1133_1_366) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_817 q p ec5220_1133_1_147 (ec5220_1133_1_492 q p) ec5220_1133_1_336 ec5220_1133_1_366 (ec5220_1133_1_832 q p (nat_lit 53125) (ec5220_1133_1_946 q p)) (ec5220_1133_1_819 q p (ec5220_1133_1_473 q p) ec5220_1133_1_313 (nat_lit 16) (ec5220_1133_1_816 q p ec5220_1133_1_1 (ec5220_1133_1_473 q p) ec5220_1133_1_293 (ec5220_1133_1_926 q p))) (ec5220_1133_1_1080 q p)

private theorem ec5220_1133_1_1101 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_811 q p) (Nat.mul (Nat.succ (nat_lit 15)) ec5220_1133_1_477) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_821 q p ec5220_1133_1_477 Bool.false (nat_lit 15) (ec5220_1133_1_1100 q p)

private theorem ec5220_1133_1_1102 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.mul (Nat.succ (nat_lit 63)) ec5220_1133_1_775) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_955 q p ec5220_1133_1_775 Bool.false (nat_lit 63) (ec5220_1133_1_1091 q p)

private theorem ec5220_1133_1_1103 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_811 q p) ec5220_1133_1_718 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_811 q p) (Nat.add ec5220_1133_1_502 ec5220_1133_1_718) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_818 q p ec5220_1133_1_502 ec5220_1133_1_718 Bool.false Bool.false (ec5220_1133_1_1101 q p)

private theorem ec5220_1133_1_1104 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec5220_1133_1_69) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_518 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_950 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108688)) (ec5220_1133_1_1096 q p)

private theorem ec5220_1133_1_1105 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) ec5220_1133_1_69 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_518 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_952 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108688)) (ec5220_1133_1_1096 q p)

private theorem ec5220_1133_1_1106 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) ec5220_1133_1_85 ec5220_1133_1_635 → @LE.le Real Real.instLE ec5220_1133_1_421 ec5220_1133_1_85 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_558 ec5220_1133_1_635) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_959 q p ec5220_1133_1_421 ec5220_1133_1_85 ec5220_1133_1_558 ec5220_1133_1_635 (ec5220_1133_1_1094 q p)

private theorem ec5220_1133_1_1107 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_735 q p) ec5220_1133_1_422) ec5220_1133_1_733 → @LE.le Real Real.instLE (ec5220_1133_1_745 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_735 q p) ec5220_1133_1_422) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_539 ec5220_1133_1_733) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_959 q p (ec5220_1133_1_745 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_735 q p) ec5220_1133_1_422) ec5220_1133_1_539 ec5220_1133_1_733 (ec5220_1133_1_1097 q p)

private theorem ec5220_1133_1_1108 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec5220_1133_1_417 q p) (ec5220_1133_1_109 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_659 ec5220_1133_1_602) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_953 q p (ec5220_1133_1_417 q p) (ec5220_1133_1_109 q p) ec5220_1133_1_659 ec5220_1133_1_602 (ec5220_1133_1_950 q p ec5220_1133_1_478 (ec5220_1133_1_417 q p) (ec5220_1133_1_937 q p) (ec5220_1133_1_980 q p)) (ec5220_1133_1_1035 q p)

private theorem ec5220_1133_1_1109 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_659 ec5220_1133_1_602) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1108 q p (ec5220_1133_1_356 q p)

private theorem ec5220_1133_1_1110 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) ec5220_1133_1_839 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_779 ec5220_1133_1_839) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_954 q p ec5220_1133_1_779 ec5220_1133_1_839 Bool.false Bool.false (ec5220_1133_1_1102 q p)

private theorem ec5220_1133_1_1111 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) ec5220_1133_1_411 ec5220_1133_1_547 → @Eq Real ec5220_1133_1_411 ec5220_1133_1_69 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_530 ec5220_1133_1_547) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_957 q p ec5220_1133_1_69 ec5220_1133_1_411 ec5220_1133_1_530 ec5220_1133_1_547 (ec5220_1133_1_1104 q p)

private theorem ec5220_1133_1_1112 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec5220_1133_1_70 ec5220_1133_1_35)) (Nat.add ec5220_1133_1_667 ec5220_1133_1_577) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec5220_1133_1_951 q p) ec5220_1133_1_70 ec5220_1133_1_35 ec5220_1133_1_667 ec5220_1133_1_577 (ec5220_1133_1_958 q p ec5220_1133_1_36 ec5220_1133_1_663 (nat_lit 4) (ec5220_1133_1_950 q p ec5220_1133_1_493 ec5220_1133_1_36 (ec5220_1133_1_939 q p) (ec5220_1133_1_978 q p))) (ec5220_1133_1_1053 q p)

private theorem ec5220_1133_1_1113 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.mul (Nat.succ (nat_lit 63)) ec5220_1133_1_777) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_955 q p ec5220_1133_1_777 Bool.false (nat_lit 63) (ec5220_1133_1_1109 q p)

private theorem ec5220_1133_1_1114 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec5220_1133_1_69 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add (nat_lit 0) ec5220_1133_1_528) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_956 q p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec5220_1133_1_69 (nat_lit 0) ec5220_1133_1_528 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec5220_1133_1_951 q p)) (ec5220_1133_1_1105 q p)

private theorem ec5220_1133_1_1115 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add (nat_lit 0) ec5220_1133_1_528) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1114 q p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec5220_1133_1_1116 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) ec5220_1133_1_34 ec5220_1133_1_568 → @Eq Real ec5220_1133_1_34 ec5220_1133_1_292 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_776 ec5220_1133_1_568) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_957 q p ec5220_1133_1_292 ec5220_1133_1_34 ec5220_1133_1_776 ec5220_1133_1_568 (ec5220_1133_1_1112 q p)

private theorem ec5220_1133_1_1117 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.mul (Nat.succ (nat_lit 657)) ec5220_1133_1_540) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_955 q p ec5220_1133_1_540 Bool.true (nat_lit 657) (ec5220_1133_1_1115 q p)

private theorem ec5220_1133_1_1118 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec5220_1133_1_567 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_417 q p) ec5220_1133_1_36) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_649 ec5220_1133_1_798) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1000 q p (ec5220_1133_1_1005 q p)

private theorem ec5220_1133_1_1119 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_649 ec5220_1133_1_798) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1118 q p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec5220_1133_1_559 q p) (ec5220_1133_1_401 q p) Bool.false (nat_lit 2) (nat_lit 1) (ec5220_1133_1_555 q p) (@Eq.refl Bool Bool.true)).1 (ec5220_1133_1_973 q p))

private theorem ec5220_1133_1_1120 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec5220_1133_1_36 ec5220_1133_1_411 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_548 ec5220_1133_1_662) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1099 q p (ec5220_1133_1_979 q p)

private theorem ec5220_1133_1_1121 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_548 ec5220_1133_1_662) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1120 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

private theorem ec5220_1133_1_1122 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.mul (Nat.succ (nat_lit 63)) ec5220_1133_1_843) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_955 q p ec5220_1133_1_843 Bool.false (nat_lit 63) (ec5220_1133_1_1119 q p)

private theorem ec5220_1133_1_1123 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.mul (Nat.succ (nat_lit 191)) ec5220_1133_1_765) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_955 q p ec5220_1133_1_765 Bool.false (nat_lit 191) (ec5220_1133_1_1121 q p)

private theorem ec5220_1133_1_1124 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) ec5220_1133_1_792 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_770 ec5220_1133_1_792) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_954 q p ec5220_1133_1_770 ec5220_1133_1_792 Bool.false Bool.false (ec5220_1133_1_1123 q p)

private theorem ec5220_1133_1_1125 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec5220_1133_1_35 ec5220_1133_1_77 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_634 ec5220_1133_1_578) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1033 q p (ec5220_1133_1_1054 q p)

private theorem ec5220_1133_1_1126 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_634 ec5220_1133_1_578) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1125 q p ec5220_1133_1_154

private theorem ec5220_1133_1_1127 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec5220_1133_1_416 q p) (ec5220_1133_1_103 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_603 ec5220_1133_1_584) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1047 q p (ec5220_1133_1_1042 q p)

private theorem ec5220_1133_1_1128 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_603 ec5220_1133_1_584) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1127 q p (ec5220_1133_1_357 q p)

private theorem ec5220_1133_1_1129 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec5220_1133_1_730 q p) (ec5220_1133_1_709 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_561 ec5220_1133_1_622) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1078 q p (ec5220_1133_1_1001 q p)

private theorem ec5220_1133_1_1130 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.mul (Nat.succ (nat_lit 63)) ec5220_1133_1_760) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_955 q p ec5220_1133_1_760 Bool.false (nat_lit 63) (ec5220_1133_1_1126 q p)

private theorem ec5220_1133_1_1131 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.mul (Nat.succ (nat_lit 63)) ec5220_1133_1_758) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_955 q p ec5220_1133_1_758 Bool.false (nat_lit 63) (ec5220_1133_1_1128 q p)

private theorem ec5220_1133_1_1132 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) ec5220_1133_1_875 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_766 ec5220_1133_1_875) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_954 q p ec5220_1133_1_766 ec5220_1133_1_875 Bool.false Bool.false (ec5220_1133_1_1130 q p)

private theorem ec5220_1133_1_1133 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_561 ec5220_1133_1_622) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1129 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec5220_1133_1_727 q p) (ec5220_1133_1_706 q p) (ec5220_1133_1_976 q p))

private theorem ec5220_1133_1_1134 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec5220_1133_1_709 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_567 q p) (ec5220_1133_1_473 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_631 ec5220_1133_1_778) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1009 q p (ec5220_1133_1_1092 q p)

private theorem ec5220_1133_1_1135 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.mul (Nat.succ (nat_lit 63)) ec5220_1133_1_751) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_955 q p ec5220_1133_1_751 Bool.false (nat_lit 63) (ec5220_1133_1_1133 q p)

private theorem ec5220_1133_1_1136 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) ec5220_1133_1_900 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_757 ec5220_1133_1_900) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_954 q p ec5220_1133_1_757 ec5220_1133_1_900 Bool.false Bool.false (ec5220_1133_1_1135 q p)

private theorem ec5220_1133_1_1137 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec5220_1133_1_421 ec5220_1133_1_85 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_558 ec5220_1133_1_635) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1106 q p (ec5220_1133_1_1025 q p)

private theorem ec5220_1133_1_1138 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_558 ec5220_1133_1_635) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1137 q p ec5220_1133_1_306

private theorem ec5220_1133_1_1139 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) ec5220_1133_1_793 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_746 ec5220_1133_1_793) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_954 q p ec5220_1133_1_746 ec5220_1133_1_793 Bool.false Bool.false (ec5220_1133_1_1138 q p)

private theorem ec5220_1133_1_1140 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (ec5220_1133_1_416 q p) (ec5220_1133_1_745 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_583 ec5220_1133_1_538) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1050 q p (ec5220_1133_1_1098 q p)

private theorem ec5220_1133_1_1141 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_631 ec5220_1133_1_778) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1134 q p ((ec5220_1133_1_696 q p).2.2.2.2.2.2.1 ((ec5220_1133_1_678 q p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec5220_1133_1_52 (ec5220_1133_1_694 q p) ec5220_1133_1_508 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec5220_1133_1_559 q p) (nat_lit 0) ec5220_1133_1_116 (ec5220_1133_1_716 q p) (ec5220_1133_1_907 q p) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec5220_1133_1_771 q p Bool.true Bool.false (ec5220_1133_1_739 q p Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec5220_1133_1_712 q p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec5220_1133_1_401 q p) (nat_lit 0) ec5220_1133_1_172 (ec5220_1133_1_717 q p) (ec5220_1133_1_876 q p) (ec5220_1133_1_973 q p))) (ec5220_1133_1_947 q p))) (ec5220_1133_1_974 q p)))

private theorem ec5220_1133_1_1142 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.mul (Nat.succ (nat_lit 63)) ec5220_1133_1_840) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_955 q p ec5220_1133_1_840 Bool.false (nat_lit 63) (ec5220_1133_1_1141 q p)

private theorem ec5220_1133_1_1143 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) ec5220_1133_1_796 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_842 ec5220_1133_1_796) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_954 q p ec5220_1133_1_842 ec5220_1133_1_796 Bool.false Bool.false (ec5220_1133_1_1142 q p)

private theorem ec5220_1133_1_1144 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_730 q p) ec5220_1133_1_422) (Nat.add ec5220_1133_1_560 ec5220_1133_1_553) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1074 q p (ec5220_1133_1_1095 q p)

private theorem ec5220_1133_1_1145 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_735 q p) ec5220_1133_1_422) (Nat.add ec5220_1133_1_556 ec5220_1133_1_553) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1087 q p (ec5220_1133_1_1095 q p)

private theorem ec5220_1133_1_1146 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec5220_1133_1_34 ec5220_1133_1_292 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_776 ec5220_1133_1_568) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1116 q p (ec5220_1133_1_1059 q p)

private theorem ec5220_1133_1_1147 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_776 ec5220_1133_1_568) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1146 q p ec5220_1133_1_298

private theorem ec5220_1133_1_1148 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.mul (Nat.succ (nat_lit 63)) ec5220_1133_1_838) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_955 q p ec5220_1133_1_838 Bool.false (nat_lit 63) (ec5220_1133_1_1147 q p)

private theorem ec5220_1133_1_1149 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_811 q p) (Nat.add ec5220_1133_1_502 ec5220_1133_1_718) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1103 q p (ec5220_1133_1_1093 q p)

private theorem ec5220_1133_1_1150 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec5220_1133_1_411 ec5220_1133_1_69 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_530 ec5220_1133_1_547) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1111 q p (ec5220_1133_1_1085 q p)

private theorem ec5220_1133_1_1151 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_530 ec5220_1133_1_547) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1150 q p ec5220_1133_1_503

private theorem ec5220_1133_1_1152 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_794 ec5220_1133_1_780) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1083 q p (ec5220_1133_1_1113 q p)

private theorem ec5220_1133_1_1153 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.mul (Nat.succ (nat_lit 657)) ec5220_1133_1_711) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_955 q p ec5220_1133_1_711 Bool.false (nat_lit 657) (ec5220_1133_1_1151 q p)

private theorem ec5220_1133_1_1154 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec5220_1133_1_139 (ec5220_1133_1_601 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 5171072) ec5220_1133_1_187 (ec5220_1133_1_799 q p) (Nat.add ec5220_1133_1_502 ec5220_1133_1_718) ec5220_1133_1_139 (ec5220_1133_1_601 q p) (Nat.mul (nat_lit 40375) ec5220_1133_1_269) (Nat.mul (nat_lit 8) ec5220_1133_1_389) (ec5220_1133_1_819 q p ec5220_1133_1_69 ec5220_1133_1_269 (nat_lit 40375) (ec5220_1133_1_816 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5171072)) (ec5220_1133_1_940 q p))) (ec5220_1133_1_820 q p (ec5220_1133_1_594 q p) ec5220_1133_1_389 (nat_lit 8) (ec5220_1133_1_814 q p ec5220_1133_1_106 (ec5220_1133_1_594 q p) (ec5220_1133_1_670 q p) (ec5220_1133_1_815 q p))) (nat_lit 31) (@Eq.refl Bool Bool.true) Bool.false (ec5220_1133_1_1149 q p)

private theorem ec5220_1133_1_1155 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) ec5220_1133_1_912 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_892 ec5220_1133_1_912) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_954 q p ec5220_1133_1_892 ec5220_1133_1_912 Bool.false Bool.false (ec5220_1133_1_1152 q p)

private theorem ec5220_1133_1_1156 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) ec5220_1133_1_767 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_726 ec5220_1133_1_767) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_954 q p ec5220_1133_1_726 ec5220_1133_1_767 Bool.false Bool.false (ec5220_1133_1_1153 q p)

private theorem ec5220_1133_1_1157 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_804 q p) (Nat.add ec5220_1133_1_282 ec5220_1133_1_373) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec5220_1133_1_804 q p) ec5220_1133_1_139 (ec5220_1133_1_601 q p) ec5220_1133_1_282 ec5220_1133_1_373 (ec5220_1133_1_808 q p ec5220_1133_1_69 ec5220_1133_1_175 (nat_lit 40375) (ec5220_1133_1_802 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10586161184)) (ec5220_1133_1_925 q p))) (ec5220_1133_1_809 q p (ec5220_1133_1_594 q p) ec5220_1133_1_311 (nat_lit 8) (ec5220_1133_1_801 q p ec5220_1133_1_64 (ec5220_1133_1_594 q p) (ec5220_1133_1_661 q p) (ec5220_1133_1_806 q p))) (ec5220_1133_1_1154 q p)

private theorem ec5220_1133_1_1158 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_804 q p) (Nat.mul (Nat.succ (nat_lit 65535)) ec5220_1133_1_456) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_807 q p ec5220_1133_1_456 Bool.false (nat_lit 65535) (ec5220_1133_1_1157 q p)

private theorem ec5220_1133_1_1159 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_804 q p) ec5220_1133_1_545 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_804 q p) (Nat.add ec5220_1133_1_485 ec5220_1133_1_545) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec5220_1133_1_804 q p) ec5220_1133_1_485 ec5220_1133_1_545 Bool.false Bool.true (ec5220_1133_1_1158 q p)

private theorem ec5220_1133_1_1160 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_804 q p) (Nat.add ec5220_1133_1_485 ec5220_1133_1_545) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1159 q p (ec5220_1133_1_807 q p ec5220_1133_1_526 Bool.true (nat_lit 7) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec5220_1133_1_804 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec5220_1133_1_594 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_582 q p) ec5220_1133_1_145) ec5220_1133_1_369 ec5220_1133_1_420 (ec5220_1133_1_808 q p (ec5220_1133_1_594 q p) ec5220_1133_1_335 (nat_lit 65536) (ec5220_1133_1_802 q p ec5220_1133_1_64 (ec5220_1133_1_594 q p) (ec5220_1133_1_661 q p) (ec5220_1133_1_806 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec5220_1133_1_804 q p) (ec5220_1133_1_582 q p) ec5220_1133_1_145 ec5220_1133_1_256 ec5220_1133_1_237 (ec5220_1133_1_801 q p ec5220_1133_1_12 (ec5220_1133_1_582 q p) ec5220_1133_1_266 (ec5220_1133_1_914 q p)) (ec5220_1133_1_824 q p (nat_lit 1048576) (ec5220_1133_1_938 q p))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.true (ec5220_1133_1_582 q p)).2.1 ((ec5220_1133_1_573 q p).1 (ec5220_1133_1_650 q p) (ec5220_1133_1_297 q p)))))

private theorem ec5220_1133_1_1161 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_770 ec5220_1133_1_792) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1124 q p (ec5220_1133_1_1089 q p)

private theorem ec5220_1133_1_1162 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT ec5220_1133_1_143 (ec5220_1133_1_582 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 10586161184) ec5220_1133_1_99 (ec5220_1133_1_791 q p) (Nat.add ec5220_1133_1_485 ec5220_1133_1_545) ec5220_1133_1_143 (ec5220_1133_1_582 q p) (Nat.mul (nat_lit 329703424) ec5220_1133_1_170) (ec5220_1133_1_121 ec5220_1133_1_12) (ec5220_1133_1_824 q p (nat_lit 329703424) (ec5220_1133_1_938 q p)) (ec5220_1133_1_802 q p ec5220_1133_1_12 (ec5220_1133_1_582 q p) ec5220_1133_1_266 (ec5220_1133_1_914 q p)) (nat_lit 7) (@Eq.refl Bool Bool.true) (ec5220_1133_1_1160 q p)

private theorem ec5220_1133_1_1163 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_829 q p) (Nat.add ec5220_1133_1_260 ec5220_1133_1_229) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec5220_1133_1_829 q p) ec5220_1133_1_143 (ec5220_1133_1_582 q p) ec5220_1133_1_260 ec5220_1133_1_229 (ec5220_1133_1_831 q p ec5220_1133_1_69 ec5220_1133_1_195 (nat_lit 329703424) (ec5220_1133_1_830 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2637627404)) (ec5220_1133_1_933 q p))) (ec5220_1133_1_826 q p ec5220_1133_1_29 (ec5220_1133_1_582 q p) ec5220_1133_1_257 (ec5220_1133_1_921 q p)) (ec5220_1133_1_1162 q p)

private theorem ec5220_1133_1_1164 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_829 q p) (Nat.mul (Nat.succ (nat_lit 1)) ec5220_1133_1_424) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec5220_1133_1_829 q p) ec5220_1133_1_424 Bool.true (nat_lit 1) (ec5220_1133_1_1163 q p)

private theorem ec5220_1133_1_1165 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_829 q p) ec5220_1133_1_454 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_829 q p) (Nat.add ec5220_1133_1_450 ec5220_1133_1_454) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec5220_1133_1_829 q p) ec5220_1133_1_450 ec5220_1133_1_454 Bool.true Bool.false (ec5220_1133_1_1164 q p)

private theorem ec5220_1133_1_1166 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_829 q p) (Nat.add ec5220_1133_1_450 ec5220_1133_1_454) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1165 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec5220_1133_1_829 q p) (ec5220_1133_1_593 q p) (ec5220_1133_1_706 q p) ec5220_1133_1_321 ec5220_1133_1_327 (ec5220_1133_1_831 q p (ec5220_1133_1_582 q p) ec5220_1133_1_243 (nat_lit 2) (ec5220_1133_1_830 q p ec5220_1133_1_29 (ec5220_1133_1_582 q p) ec5220_1133_1_257 (ec5220_1133_1_921 q p))) (ec5220_1133_1_826 q p ec5220_1133_1_53 (ec5220_1133_1_706 q p) (ec5220_1133_1_660 q p) (ec5220_1133_1_828 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec5220_1133_1_451 q p) (ec5220_1133_1_559 q p) (ec5220_1133_1_414 q p) (ec5220_1133_1_706 q p) (ec5220_1133_1_593 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec5220_1133_1_507 q p (ec5220_1133_1_559 q p)) (ec5220_1133_1_706 q p) (ec5220_1133_1_734 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec5220_1133_1_451 q p) (ec5220_1133_1_559 q p) (ec5220_1133_1_527 q p) (ec5220_1133_1_621 q p) (ec5220_1133_1_734 q p) (ec5220_1133_1_460 q p) (ec5220_1133_1_564 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec5220_1133_1_559 q p) (ec5220_1133_1_527 q p) ec5220_1133_1_69 (ec5220_1133_1_527 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec5220_1133_1_527 q p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec5220_1133_1_559 q p) (ec5220_1133_1_451 q p) (ec5220_1133_1_621 q p) (ec5220_1133_1_527 q p) (ec5220_1133_1_734 q p) (ec5220_1133_1_564 q p) (ec5220_1133_1_460 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec5220_1133_1_559 q p) ec5220_1133_1_69 (ec5220_1133_1_527 q p) (ec5220_1133_1_527 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec5220_1133_1_527 q p))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec5220_1133_1_451 q p) (nat_lit 2) (ec5220_1133_1_401 q p) (ec5220_1133_1_582 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec5220_1133_1_582 q p))) (ec5220_1133_1_769 q p)))

private theorem ec5220_1133_1_1167 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT ec5220_1133_1_142 (ec5220_1133_1_706 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 2637627404) ec5220_1133_1_120 (ec5220_1133_1_823 q p) (Nat.add ec5220_1133_1_450 ec5220_1133_1_454) ec5220_1133_1_142 (ec5220_1133_1_706 q p) (Nat.mul (nat_lit 659406848) ec5220_1133_1_211) (ec5220_1133_1_156 ec5220_1133_1_53) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec5220_1133_1_829 q p) ec5220_1133_1_69 ec5220_1133_1_211 (nat_lit 659406848) (ec5220_1133_1_826 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2637627404)) (ec5220_1133_1_933 q p))) (ec5220_1133_1_830 q p ec5220_1133_1_53 (ec5220_1133_1_706 q p) (ec5220_1133_1_660 q p) (ec5220_1133_1_828 q p)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec5220_1133_1_1166 q p)

private theorem ec5220_1133_1_1168 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (ec5220_1133_1_706 q p) (ec5220_1133_1_727 q p) → @LT.lt Real Real.instLT ec5220_1133_1_142 (ec5220_1133_1_727 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_729 q p (ec5220_1133_1_727 q p) (ec5220_1133_1_1167 q p)

private theorem ec5220_1133_1_1169 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (ec5220_1133_1_706 q p) (ec5220_1133_1_732 q p) → @LT.lt Real Real.instLT ec5220_1133_1_142 (ec5220_1133_1_732 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_729 q p (ec5220_1133_1_732 q p) (ec5220_1133_1_1167 q p)

private theorem ec5220_1133_1_1170 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT ec5220_1133_1_142 (ec5220_1133_1_732 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1169 q p (ec5220_1133_1_707 q p).1

private theorem ec5220_1133_1_1171 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_746 ec5220_1133_1_793) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1139 q p (ec5220_1133_1_1079 q p)

private theorem ec5220_1133_1_1172 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_788 q p) (Nat.add ec5220_1133_1_259 ec5220_1133_1_261) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_789 q p ec5220_1133_1_142 (ec5220_1133_1_732 q p) ec5220_1133_1_259 ec5220_1133_1_261 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec5220_1133_1_788 q p) ec5220_1133_1_69 ec5220_1133_1_161 (nat_lit 659406848) (ec5220_1133_1_787 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2637627400)) (ec5220_1133_1_923 q p))) (ec5220_1133_1_784 q p ec5220_1133_1_26 (ec5220_1133_1_732 q p) ec5220_1133_1_267 (ec5220_1133_1_909 q p)) (ec5220_1133_1_1170 q p)

private theorem ec5220_1133_1_1173 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_788 q p) ec5220_1133_1_353 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_788 q p) (Nat.add ec5220_1133_1_423 ec5220_1133_1_353) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_790 q p ec5220_1133_1_423 ec5220_1133_1_353 Bool.true Bool.true (ec5220_1133_1_1172 q p)

private theorem ec5220_1133_1_1174 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT ec5220_1133_1_142 (ec5220_1133_1_727 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1168 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec5220_1133_1_727 q p) (ec5220_1133_1_706 q p) (ec5220_1133_1_976 q p))

private theorem ec5220_1133_1_1175 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_788 q p) (Nat.add ec5220_1133_1_423 ec5220_1133_1_353) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1173 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec5220_1133_1_788 q p) ec5220_1133_1_264 Bool.true (nat_lit 659406844) (ec5220_1133_1_789 q p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec5220_1133_1_69 (nat_lit 0) ec5220_1133_1_203 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec5220_1133_1_788 q p)) (ec5220_1133_1_936 q p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec5220_1133_1_1176 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_754 q p) (Nat.add ec5220_1133_1_183 ec5220_1133_1_168) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_759 q p ec5220_1133_1_142 (ec5220_1133_1_727 q p) ec5220_1133_1_183 ec5220_1133_1_168 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec5220_1133_1_754 q p) ec5220_1133_1_69 ec5220_1133_1_111 (nat_lit 659406848) (ec5220_1133_1_756 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2637627396)) (ec5220_1133_1_899 q p))) (ec5220_1133_1_753 q p ec5220_1133_1_27 (ec5220_1133_1_727 q p) ec5220_1133_1_277 (ec5220_1133_1_755 q p)) (ec5220_1133_1_1174 q p)

private theorem ec5220_1133_1_1177 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_754 q p) ec5220_1133_1_305 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_754 q p) (Nat.add ec5220_1133_1_392 ec5220_1133_1_305) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec5220_1133_1_754 q p) ec5220_1133_1_392 ec5220_1133_1_305 Bool.true Bool.true (ec5220_1133_1_1176 q p)

private theorem ec5220_1133_1_1178 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_754 q p) (Nat.add ec5220_1133_1_392 ec5220_1133_1_305) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1177 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec5220_1133_1_754 q p) ec5220_1133_1_204 Bool.true (nat_lit 659406846) (ec5220_1133_1_759 q p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec5220_1133_1_69 (nat_lit 0) ec5220_1133_1_88 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec5220_1133_1_754 q p)) (ec5220_1133_1_918 q p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec5220_1133_1_1179 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_788 q p) (Nat.add ec5220_1133_1_435 ec5220_1133_1_524) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_790 q p ec5220_1133_1_435 ec5220_1133_1_524 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec5220_1133_1_788 q p) ec5220_1133_1_135 ec5220_1133_1_131 ec5220_1133_1_333 ec5220_1133_1_268 (ec5220_1133_1_787 q p ec5220_1133_1_38 ec5220_1133_1_135 (ec5220_1133_1_747 q p) (ec5220_1133_1_785 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec5220_1133_1_788 q p) ec5220_1133_1_69 ec5220_1133_1_203 (nat_lit 3) (ec5220_1133_1_936 q p)) ec5220_1133_1_543) (ec5220_1133_1_1175 q p)

private theorem ec5220_1133_1_1180 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec5220_1133_1_69 (ec5220_1133_1_727 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 2637627396) ec5220_1133_1_66 (ec5220_1133_1_743 q p) (Nat.add ec5220_1133_1_392 ec5220_1133_1_305) ec5220_1133_1_69 (ec5220_1133_1_727 q p) ec5220_1133_1_88 (ec5220_1133_1_73 ec5220_1133_1_27) (ec5220_1133_1_918 q p) (ec5220_1133_1_756 q p ec5220_1133_1_27 (ec5220_1133_1_727 q p) ec5220_1133_1_277 (ec5220_1133_1_755 q p)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.true (ec5220_1133_1_1178 q p)

private theorem ec5220_1133_1_1181 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec5220_1133_1_135 (ec5220_1133_1_732 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 2637627400) ec5220_1133_1_112 (ec5220_1133_1_774 q p) (Nat.add ec5220_1133_1_435 ec5220_1133_1_524) ec5220_1133_1_135 (ec5220_1133_1_732 q p) (ec5220_1133_1_155 ec5220_1133_1_38) (ec5220_1133_1_129 ec5220_1133_1_26) (ec5220_1133_1_784 q p ec5220_1133_1_38 ec5220_1133_1_135 (ec5220_1133_1_747 q p) (ec5220_1133_1_785 q p)) (ec5220_1133_1_787 q p ec5220_1133_1_26 (ec5220_1133_1_732 q p) ec5220_1133_1_267 (ec5220_1133_1_909 q p)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.true (ec5220_1133_1_1179 q p)

private theorem ec5220_1133_1_1182 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (ec5220_1133_1_735 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_730 q p) ec5220_1133_1_422) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_557 ec5220_1133_1_737) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1088 q p (ec5220_1133_1_1144 q p)

private theorem ec5220_1133_1_1183 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_849 q p) (Nat.add ec5220_1133_1_163 ec5220_1133_1_280) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec5220_1133_1_849 q p) ec5220_1133_1_69 (ec5220_1133_1_727 q p) ec5220_1133_1_163 ec5220_1133_1_280 (ec5220_1133_1_851 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec5220_1133_1_944 q p)) (ec5220_1133_1_943 q p) (ec5220_1133_1_1180 q p)

private theorem ec5220_1133_1_1184 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_867 q p) (Nat.add ec5220_1133_1_344 ec5220_1133_1_280) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec5220_1133_1_867 q p) ec5220_1133_1_135 (ec5220_1133_1_732 q p) ec5220_1133_1_344 ec5220_1133_1_280 (ec5220_1133_1_869 q p ec5220_1133_1_68 ec5220_1133_1_135 (ec5220_1133_1_847 q p) (ec5220_1133_1_860 q p)) (ec5220_1133_1_965 q p) (ec5220_1133_1_1181 q p)

private theorem ec5220_1133_1_1185 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (ec5220_1133_1_745 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_735 q p) ec5220_1133_1_422) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_539 ec5220_1133_1_733) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1107 q p (ec5220_1133_1_1145 q p)

private theorem ec5220_1133_1_1186 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_805 ec5220_1133_1_885) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1045 q p (ec5220_1133_1_1161 q p)

private theorem ec5220_1133_1_1187 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_779 ec5220_1133_1_839) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1110 q p (ec5220_1133_1_1148 q p)

private theorem ec5220_1133_1_1188 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_849 q p) (Nat.add ec5220_1133_1_511 ec5220_1133_1_409) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec5220_1133_1_849 q p) ec5220_1133_1_511 ec5220_1133_1_409 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec5220_1133_1_849 q p) (ec5220_1133_1_732 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_727 q p) ec5220_1133_1_69) ec5220_1133_1_344 ec5220_1133_1_410 (ec5220_1133_1_851 q p ec5220_1133_1_68 (ec5220_1133_1_732 q p) (ec5220_1133_1_744 q p) (ec5220_1133_1_850 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec5220_1133_1_849 q p) (ec5220_1133_1_727 q p) ec5220_1133_1_69 ec5220_1133_1_280 ec5220_1133_1_217 (ec5220_1133_1_943 q p) (ec5220_1133_1_852 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec5220_1133_1_944 q p))) (ec5220_1133_1_707 q p).2.1) (ec5220_1133_1_1183 q p)

private theorem ec5220_1133_1_1189 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_867 q p) (Nat.add ec5220_1133_1_510 ec5220_1133_1_436) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec5220_1133_1_867 q p) ec5220_1133_1_510 ec5220_1133_1_436 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec5220_1133_1_867 q p) (ec5220_1133_1_742 q p) (ec5220_1133_1_741 q p) ec5220_1133_1_163 ec5220_1133_1_446 (ec5220_1133_1_869 q p (nat_lit 1) (ec5220_1133_1_742 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec5220_1133_1_966 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec5220_1133_1_867 q p) (ec5220_1133_1_732 q p) ec5220_1133_1_135 ec5220_1133_1_280 ec5220_1133_1_347 (ec5220_1133_1_965 q p) (ec5220_1133_1_861 q p ec5220_1133_1_68 ec5220_1133_1_135 (ec5220_1133_1_847 q p) (ec5220_1133_1_860 q p))) (ec5220_1133_1_736 q p)) (ec5220_1133_1_1184 q p)

private theorem ec5220_1133_1_1190 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) ec5220_1133_1_904 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_895 ec5220_1133_1_904) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_954 q p ec5220_1133_1_895 ec5220_1133_1_904 Bool.false Bool.false (ec5220_1133_1_1187 q p)

private theorem ec5220_1133_1_1191 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (ec5220_1133_1_732 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec5220_1133_1_727 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 16) ec5220_1133_1_113 (ec5220_1133_1_844 q p) (Nat.add ec5220_1133_1_511 ec5220_1133_1_409) (ec5220_1133_1_732 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec5220_1133_1_727 q p)) ec5220_1133_1_347 ec5220_1133_1_332 (ec5220_1133_1_852 q p ec5220_1133_1_68 (ec5220_1133_1_732 q p) (ec5220_1133_1_744 q p) (ec5220_1133_1_850 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec5220_1133_1_849 q p) (ec5220_1133_1_727 q p) ec5220_1133_1_273 (nat_lit 2) (ec5220_1133_1_851 q p ec5220_1133_1_8 (ec5220_1133_1_727 q p) ec5220_1133_1_236 (ec5220_1133_1_924 q p))) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec5220_1133_1_1188 q p)

private theorem ec5220_1133_1_1192 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (ec5220_1133_1_742 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec5220_1133_1_732 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 16) ec5220_1133_1_113 (ec5220_1133_1_859 q p) (Nat.add ec5220_1133_1_510 ec5220_1133_1_436) (ec5220_1133_1_742 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec5220_1133_1_732 q p)) ec5220_1133_1_217 ec5220_1133_1_332 (ec5220_1133_1_861 q p (nat_lit 1) (ec5220_1133_1_742 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec5220_1133_1_966 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec5220_1133_1_867 q p) (ec5220_1133_1_732 q p) ec5220_1133_1_273 (nat_lit 2) (ec5220_1133_1_869 q p ec5220_1133_1_8 (ec5220_1133_1_732 q p) (ec5220_1133_1_750 q p) (ec5220_1133_1_930 q p))) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec5220_1133_1_1189 q p)

private theorem ec5220_1133_1_1193 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec5220_1133_1_742 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 1) (ec5220_1133_1_732 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_987 q p (ec5220_1133_1_1192 q p)

private theorem ec5220_1133_1_1194 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_726 ec5220_1133_1_767) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1156 q p (ec5220_1133_1_1131 q p)

private theorem ec5220_1133_1_1195 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_766 ec5220_1133_1_875) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1132 q p (ec5220_1133_1_1171 q p)

private theorem ec5220_1133_1_1196 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_892 ec5220_1133_1_912) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1155 q p (ec5220_1133_1_1186 q p)

private theorem ec5220_1133_1_1197 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_539 ec5220_1133_1_733) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1185 q p (ec5220_1133_1_1193 q p)

private theorem ec5220_1133_1_1198 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.mul (Nat.succ (nat_lit 63)) ec5220_1133_1_795) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_955 q p ec5220_1133_1_795 Bool.false (nat_lit 63) (ec5220_1133_1_1197 q p)

private theorem ec5220_1133_1_1199 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_895 ec5220_1133_1_904) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1190 q p (ec5220_1133_1_1195 q p)

private theorem ec5220_1133_1_1200 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) ec5220_1133_1_935 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_929 ec5220_1133_1_935) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_954 q p ec5220_1133_1_929 ec5220_1133_1_935 Bool.false Bool.true (ec5220_1133_1_1199 q p)

private theorem ec5220_1133_1_1201 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_842 ec5220_1133_1_796) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1143 q p (ec5220_1133_1_1198 q p)

private theorem ec5220_1133_1_1202 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_757 ec5220_1133_1_900) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1136 q p (ec5220_1133_1_1201 q p)

private theorem ec5220_1133_1_1203 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1322295308) ec5220_1133_1_221 (ec5220_1133_1_873 q p) ec5220_1133_1_98 (ec5220_1133_1_857 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_934 q p

private theorem ec5220_1133_1_1206 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_879 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_879 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_879 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_883 q p

private theorem ec5220_1133_1_1207 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1322295288) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1322295288) ec5220_1133_1_42 (ec5220_1133_1_748 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1322295288) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1322295288) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1322295288) ec5220_1133_1_42 (ec5220_1133_1_748 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_42 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_764 q p

private theorem ec5220_1133_1_1209 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_954 q p

private theorem ec5220_1133_1_1210 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_879 q p) ec5220_1133_1_69 ec5220_1133_1_281 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_879 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec5220_1133_1_69) (Nat.mul n ec5220_1133_1_281) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_891 q p

private theorem ec5220_1133_1_1211 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1322295308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1322295308) ec5220_1133_1_221 (ec5220_1133_1_873 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1322295308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1322295308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1322295308) ec5220_1133_1_221 (ec5220_1133_1_873 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_221 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_880 q p

private theorem ec5220_1133_1_1213 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1322295288) ec5220_1133_1_42 (ec5220_1133_1_748 q p) ec5220_1133_1_42 (ec5220_1133_1_748 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_761 q p

private theorem ec5220_1133_1_1214 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1322295308) ec5220_1133_1_221 (ec5220_1133_1_873 q p) ec5220_1133_1_221 (ec5220_1133_1_873 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_878 q p

private theorem ec5220_1133_1_1215 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1322295308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1322295308) ec5220_1133_1_221 (ec5220_1133_1_873 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1322295308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1322295308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1322295308) ec5220_1133_1_221 (ec5220_1133_1_873 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_221 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_882 q p

private theorem ec5220_1133_1_1216 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1322295288) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1322295288) ec5220_1133_1_42 (ec5220_1133_1_748 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1322295288) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1322295288) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1322295288) ec5220_1133_1_42 (ec5220_1133_1_748 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_42 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_762 q p

private theorem ec5220_1133_1_1217 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1322295288) ec5220_1133_1_42 (ec5220_1133_1_748 q p) ec5220_1133_1_0 ec5220_1133_1_288 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_901 q p

private theorem ec5220_1133_1_1218 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1322295308) ec5220_1133_1_221 (ec5220_1133_1_873 q p) ec5220_1133_1_40 (ec5220_1133_1_772 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_967 q p

private theorem ec5220_1133_1_1219 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_955 q p

private theorem ec5220_1133_1_1220 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_763 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_763 q p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_763 q p) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_768 q p

private theorem ec5220_1133_1_1222 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1322295308) ec5220_1133_1_221 (ec5220_1133_1_873 q p)) ec5220_1133_1_69 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_221 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_975 q p

private theorem ec5220_1133_1_1225 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), Not (@LE.le Real Real.instLE (ec5220_1133_1_742 q p) (ec5220_1133_1_404 q p)) → @LT.lt Real Real.instLT (ec5220_1133_1_1223 q p) (ec5220_1133_1_1208 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Not (@LE.le Real Real.instLE (ec5220_1133_1_742 q p) (ec5220_1133_1_404 q p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec5220_1133_1_1208 q p) (ec5220_1133_1_1223 q p) h

private theorem ec5220_1133_1_1226 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), Not (@LE.le Real Real.instLE (ec5220_1133_1_742 q p) (ec5220_1133_1_404 q p)) → False :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Not (@LE.le Real Real.instLE (ec5220_1133_1_742 q p) (ec5220_1133_1_404 q p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p) (Nat.add ec5220_1133_1_962 ec5220_1133_1_968) (ec5220_1133_1_1209 q p ec5220_1133_1_962 ec5220_1133_1_968 Bool.true Bool.true (ec5220_1133_1_1209 q p ec5220_1133_1_911 ec5220_1133_1_928 Bool.true Bool.false (ec5220_1133_1_1209 q p ec5220_1133_1_841 ec5220_1133_1_845 Bool.true Bool.false (ec5220_1133_1_1209 q p ec5220_1133_1_810 ec5220_1133_1_549 Bool.true Bool.true (ec5220_1133_1_1219 q p ec5220_1133_1_800 Bool.true (nat_lit 63) (ec5220_1133_1_1182 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt Bool.true Bool.false Bool.false (nat_lit 0) (nat_lit 1) (ec5220_1133_1_1221 q p) (ec5220_1133_1_727 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1322295288) ec5220_1133_1_42 (ec5220_1133_1_748 q p) (Nat.add ec5220_1133_1_394 ec5220_1133_1_300) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec5220_1133_1_1221 q p) (nat_lit 0) (ec5220_1133_1_81 ec5220_1133_1_0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec5220_1133_1_1212 q p)) (ec5220_1133_1_1207 q p ec5220_1133_1_0 (ec5220_1133_1_1221 q p) ec5220_1133_1_288 (ec5220_1133_1_1213 q p)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec5220_1133_1_1212 q p) ec5220_1133_1_394 ec5220_1133_1_300 Bool.true Bool.true (ec5220_1133_1_1220 q p ec5220_1133_1_150 (ec5220_1133_1_1221 q p) ec5220_1133_1_210 ec5220_1133_1_174 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec5220_1133_1_1212 q p) ec5220_1133_1_69 ec5220_1133_1_100 (nat_lit 330573821) (ec5220_1133_1_1207 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1322295288)) (ec5220_1133_1_1217 q p))) (ec5220_1133_1_1216 q p ec5220_1133_1_0 (ec5220_1133_1_1221 q p) ec5220_1133_1_288 (ec5220_1133_1_1213 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1322295308) ec5220_1133_1_221 (ec5220_1133_1_873 q p) (Nat.add ec5220_1133_1_497 ec5220_1133_1_684) ec5220_1133_1_150 (ec5220_1133_1_1221 q p) (Nat.mul (nat_lit 330573821) ec5220_1133_1_281) (ec5220_1133_1_226 ec5220_1133_1_40) (ec5220_1133_1_1210 q p (nat_lit 330573821) (ec5220_1133_1_1222 q p)) (ec5220_1133_1_1211 q p ec5220_1133_1_40 (ec5220_1133_1_1221 q p) (ec5220_1133_1_1204 q p) (ec5220_1133_1_1203 q p)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec5220_1133_1_1206 q p ec5220_1133_1_497 ec5220_1133_1_684 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec5220_1133_1_1224 q p) ec5220_1133_1_135 ec5220_1133_1_131 ec5220_1133_1_387 ec5220_1133_1_326 (ec5220_1133_1_1211 q p ec5220_1133_1_98 ec5220_1133_1_135 (ec5220_1133_1_1205 q p) (ec5220_1133_1_1214 q p)) (ec5220_1133_1_1210 q p (nat_lit 3) (ec5220_1133_1_1222 q p)) ec5220_1133_1_543) (ec5220_1133_1_1206 q p ec5220_1133_1_462 ec5220_1133_1_562 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec5220_1133_1_1224 q p) ec5220_1133_1_137 (ec5220_1133_1_1208 q p) ec5220_1133_1_307 ec5220_1133_1_340 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec5220_1133_1_1224 q p) ec5220_1133_1_69 ec5220_1133_1_235 (nat_lit 330573824) (ec5220_1133_1_1211 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1322295308)) (ec5220_1133_1_969 q p))) (ec5220_1133_1_1215 q p ec5220_1133_1_19 (ec5220_1133_1_1208 q p) ec5220_1133_1_232 (ec5220_1133_1_1218 q p)) (ec5220_1133_1_1070 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken (ec5220_1133_1_1223 q p) (ec5220_1133_1_1208 q p) (ec5220_1133_1_1225 q p h)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec5220_1133_1_1224 q p) (ec5220_1133_1_1208 q p) (ec5220_1133_1_741 q p) ec5220_1133_1_339 ec5220_1133_1_504 (ec5220_1133_1_1211 q p ec5220_1133_1_19 (ec5220_1133_1_1208 q p) ec5220_1133_1_232 (ec5220_1133_1_1218 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec5220_1133_1_1224 q p) (ec5220_1133_1_1221 q p) ec5220_1133_1_135 ec5220_1133_1_359 ec5220_1133_1_386 (ec5220_1133_1_1215 q p ec5220_1133_1_40 (ec5220_1133_1_1221 q p) (ec5220_1133_1_1204 q p) (ec5220_1133_1_1203 q p)) (ec5220_1133_1_1215 q p ec5220_1133_1_98 ec5220_1133_1_135 (ec5220_1133_1_1205 q p) (ec5220_1133_1_1214 q p))) (ec5220_1133_1_736 q p)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec5220_1133_1_1212 q p) ec5220_1133_1_218 Bool.true (nat_lit 330573820) (ec5220_1133_1_1220 q p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec5220_1133_1_69 (nat_lit 0) ec5220_1133_1_115 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec5220_1133_1_1212 q p)) (ec5220_1133_1_1216 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1322295288)) (ec5220_1133_1_1217 q p)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))) (ec5220_1133_1_1191 q p)))) (ec5220_1133_1_1117 q p)) (ec5220_1133_1_1194 q p)) (ec5220_1133_1_1196 q p)) (ec5220_1133_1_1200 q p (ec5220_1133_1_1209 q p ec5220_1133_1_893 ec5220_1133_1_917 Bool.true Bool.false (ec5220_1133_1_1209 q p ec5220_1133_1_740 ec5220_1133_1_846 Bool.true Bool.false (ec5220_1133_1_1219 q p ec5220_1133_1_738 Bool.true (nat_lit 63) (ec5220_1133_1_1140 q p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec5220_1133_1_1223 q p) (ec5220_1133_1_1208 q p) (ec5220_1133_1_1225 q p h) ((ec5220_1133_1_350 q p).1 (ec5220_1133_1_972 q p))))) (ec5220_1133_1_1122 q p)) (ec5220_1133_1_1202 q p)))) (@Eq.refl Bool Bool.true)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem card_bin_le : (Fintype.card p.Bin : ℝ) ≤ p.B ^ 381 := by
  rw [p.card_bin, count_eq]
  exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec5220_1133_1_742 q p) (ec5220_1133_1_404 q p)) (ec5220_1133_1_1226 q p))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Construct_Pulse
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_toPL _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.cell_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_neg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_smul _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.Window.trims_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_append _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_cons _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_nil _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Building the filtered multiplication circuit

This proves the construction step of the pulse theorem
(`Construction`), using the integer split theorem.
See "The circuit" and t:born. We follow the algorithm and reason
compositionally about birth cost using `Birth.Can`. In particular,
the results of earlier steps are available at all later stages of
the construction.

Order:

* Set up budgets for log widths and birth errors.
* Derive vector fan and gap split rules (`Toolkit`).
* Construct a branch with small-width factor packets, then the
  two-branch multiplication step (`fork`).
* Iterate, bounding log widths linearly in degree times `log⁴ B`.

We need just two copies of the computation: lead and full (rather
than operating coefficientwise on polynomials). They are run as
a single circuit over the product ring. In particular, the two
have common geometry.
-/

noncomputable section

open NumberField

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
namespace Build

/-!
### Budgets for the circuit construction

We use **integer** budgets for log widths: one unit is
`(log B)⁴ / 10`, enough to cover a split (fan or gap), a sum
over all bins, or a subtraction. This gives simple width
bookkeeping as we follow the pulse algorithm; ten units per
stage suffice.

Similarly `fee` is our unit for birth error, namely the allowance
for one gap split on a paired signal (`2n` scalars). A fee also
suffices for all fan splits of a branch. Thus a stage incurs
at most three fees.
-/

section

variable {q : ℕ} (p : Params q)

theorem step_nonneg : 0 ≤ step p := by
  unfold step
  positivity

variable {p}

namespace Room
variable (h : Room p)
include h

omit h in
theorem _root_.ec51394_2794_1_4 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (nat_lit 10)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kinv Bool.false (nat_lit 10)

omit h in
theorem _root_.ec51394_2794_1_63 :
    ∀ (m n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt Bool.false Bool.false Bool.false

omit h in
theorem _root_.ec51394_2794_1_106 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0)

omit h in
theorem _root_.ec51394_2794_1_219 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 390625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 390625) (nat_lit 8) (nat_lit 5) (@Eq.refl Bool Bool.true)

omit h in
theorem _root_.ec51394_2794_1_228 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 625) (nat_lit 4) (nat_lit 5) (@Eq.refl Bool Bool.true)

omit h in
theorem _root_.ec51394_2794_1_261 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5204) ec51394_2794_1_186) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5204) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5204) ec51394_2794_1_186 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5204) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5204) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5204) ec51394_2794_1_186 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec51394_2794_1_186 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 5204) ec51394_2794_1_186

omit h in
theorem _root_.ec51394_2794_1_284 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5204) ec51394_2794_1_186) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5204) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5204) ec51394_2794_1_186 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5204) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5204) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5204) ec51394_2794_1_186 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec51394_2794_1_186 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 5204) ec51394_2794_1_186

omit h in
theorem _root_.ec51394_2794_1_301 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5204) ec51394_2794_1_186) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5204) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5204) ec51394_2794_1_186 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5204) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5204) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5204) ec51394_2794_1_186 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 5204) ec51394_2794_1_186

omit h in
theorem _root_.ec51394_2794_1_306 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5204) ec51394_2794_1_186), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5204) ec51394_2794_1_186 s ec51394_2794_1_186 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 5204) ec51394_2794_1_186

omit h in
theorem _root_.ec51394_2794_1_337 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5204) ec51394_2794_1_186) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5204) ec51394_2794_1_186 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5204) ec51394_2794_1_186 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 5204) ec51394_2794_1_186 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5204) ec51394_2794_1_186 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 5204) ec51394_2794_1_186

omit h in
theorem _root_.ec51394_2794_1_505 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 10) (nat_lit 1) (nat_lit 2) (nat_lit 5) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)

omit h in
theorem _root_.ec51394_2794_1_506 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_2794_1_225 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec51394_2794_1_225 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)

omit h in
theorem _root_.ec51394_2794_1_508 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 10000) (nat_lit 4) (nat_lit 2) (nat_lit 625) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)

omit h in
theorem _root_.ec51394_2794_1_511 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 100000000) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 390625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 100000000) (nat_lit 8) (nat_lit 2) (nat_lit 390625) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)

omit h in
theorem _root_.ec51394_2794_1_512 :
    @LE.le Real Real.instLE ec51394_2794_1_225 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec51394_2794_1_225 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)

omit h in
theorem _root_.ec51394_2794_1_513 :
    And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)

omit h in
theorem _root_.ec51394_2794_1_514 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  ec51394_2794_1_513.1

omit h in
theorem _root_.ec51394_2794_1_845 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec51394_2794_1_739 ec51394_2794_1_114) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec51394_2794_1_114) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec51394_2794_1_114) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec51394_2794_1_739 ec51394_2794_1_114 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

omit h in
theorem _root_.ec51394_2794_1_950 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1116576) ec51394_2794_1_185 ec51394_2794_1_873 ec51394_2794_1_185 ec51394_2794_1_873 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1116576) ec51394_2794_1_185 ec51394_2794_1_873

omit h in
theorem _root_.ec51394_2794_1_951 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44308) ec51394_2794_1_160 ec51394_2794_1_884 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44308) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44308) ec51394_2794_1_160 ec51394_2794_1_884 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 44308) ec51394_2794_1_160 ec51394_2794_1_884

omit h in
theorem _root_.ec51394_2794_1_952 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1116576) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1116576) ec51394_2794_1_185 ec51394_2794_1_873 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1116576) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1116576) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1116576) ec51394_2794_1_185 ec51394_2794_1_873) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec51394_2794_1_185 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1116576) ec51394_2794_1_185 ec51394_2794_1_873

omit h in
theorem _root_.ec51394_2794_1_953 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44308) ec51394_2794_1_160 ec51394_2794_1_884 ec51394_2794_1_160 ec51394_2794_1_884 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 44308) ec51394_2794_1_160 ec51394_2794_1_884

omit h in
theorem _root_.ec51394_2794_1_954 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23568) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23568) ec51394_2794_1_164 ec51394_2794_1_872 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23568) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23568) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23568) ec51394_2794_1_164 ec51394_2794_1_872 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 23568) ec51394_2794_1_164 ec51394_2794_1_872

omit h in
theorem _root_.ec51394_2794_1_955 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1116576) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1116576) ec51394_2794_1_185 ec51394_2794_1_873 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1116576) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1116576) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1116576) ec51394_2794_1_185 ec51394_2794_1_873) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec51394_2794_1_185 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1116576) ec51394_2794_1_185 ec51394_2794_1_873

omit h in
theorem _root_.ec51394_2794_1_957 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23568) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23568) ec51394_2794_1_164 ec51394_2794_1_872 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23568) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23568) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23568) ec51394_2794_1_164 ec51394_2794_1_872) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec51394_2794_1_164 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 23568) ec51394_2794_1_164 ec51394_2794_1_872

omit h in
theorem _root_.ec51394_2794_1_959 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23568) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23568) ec51394_2794_1_164 ec51394_2794_1_872 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23568) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23568) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23568) ec51394_2794_1_164 ec51394_2794_1_872) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec51394_2794_1_164 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 23568) ec51394_2794_1_164 ec51394_2794_1_872

omit h in
theorem _root_.ec51394_2794_1_961 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23568) ec51394_2794_1_164 ec51394_2794_1_872 ec51394_2794_1_164 ec51394_2794_1_872 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 23568) ec51394_2794_1_164 ec51394_2794_1_872

omit h in
theorem _root_.ec51394_2794_1_962 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44308) ec51394_2794_1_160 ec51394_2794_1_884 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44308) ec51394_2794_1_160 ec51394_2794_1_884) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec51394_2794_1_160 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 44308) ec51394_2794_1_160 ec51394_2794_1_884

omit h in
theorem _root_.ec51394_2794_1_963 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44308) ec51394_2794_1_160 ec51394_2794_1_884 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44308) ec51394_2794_1_160 ec51394_2794_1_884) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec51394_2794_1_160 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 44308) ec51394_2794_1_160 ec51394_2794_1_884

omit h in
theorem _root_.ec51394_2794_1_965 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1116576) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1116576) ec51394_2794_1_185 ec51394_2794_1_873 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1116576) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1116576) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1116576) ec51394_2794_1_185 ec51394_2794_1_873 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1116576) ec51394_2794_1_185 ec51394_2794_1_873

omit h in
theorem _root_.ec51394_2794_1_966 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_2794_1_958 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_2794_1_958 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec51394_2794_1_958

omit h in
theorem _root_.ec51394_2794_1_967 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec51394_2794_1_960 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec51394_2794_1_960 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec51394_2794_1_960

omit h in
theorem _root_.ec51394_2794_1_968 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_2794_1_960 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_2794_1_960 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec51394_2794_1_960

omit h in
theorem _root_.ec51394_2794_1_969 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_2794_1_960 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_2794_1_960 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec51394_2794_1_960

omit h in
theorem _root_.ec51394_2794_1_971 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_2794_1_964 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_2794_1_964 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec51394_2794_1_964

omit h in
theorem _root_.ec51394_2794_1_974 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_2794_1_964 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_2794_1_964 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec51394_2794_1_964

omit h in
theorem _root_.ec51394_2794_1_977 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec51394_2794_1_964 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec51394_2794_1_964 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec51394_2794_1_964

omit h in
theorem _root_.ec51394_2794_1_982 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec51394_2794_1_112 ec51394_2794_1_938 ec51394_2794_1_112 ec51394_2794_1_938 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec51394_2794_1_112 ec51394_2794_1_938

omit h in
theorem _root_.ec51394_2794_1_985 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec51394_2794_1_112 ec51394_2794_1_938 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec51394_2794_1_112 ec51394_2794_1_938) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec51394_2794_1_112 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec51394_2794_1_112 ec51394_2794_1_938

omit h in
theorem _root_.ec51394_2794_1_987 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec51394_2794_1_112 ec51394_2794_1_938 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec51394_2794_1_112 ec51394_2794_1_938) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec51394_2794_1_112 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec51394_2794_1_112 ec51394_2794_1_938

omit h in
theorem _root_.ec51394_2794_1_990 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_2794_1_984 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_2794_1_984 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec51394_2794_1_984

omit h in
theorem _root_.ec51394_2794_1_991 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_2794_1_984 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_2794_1_984 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec51394_2794_1_984

omit h in
theorem _root_.ec51394_2794_1_1043 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 109096) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 109096) ec51394_2794_1_280 ec51394_2794_1_981 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 109096) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 109096) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 109096) ec51394_2794_1_280 ec51394_2794_1_981) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec51394_2794_1_280 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 109096) ec51394_2794_1_280 ec51394_2794_1_981

omit h in
theorem _root_.ec51394_2794_1_1044 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 109096) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 109096) ec51394_2794_1_280 ec51394_2794_1_981 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 109096) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 109096) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 109096) ec51394_2794_1_280 ec51394_2794_1_981 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 109096) ec51394_2794_1_280 ec51394_2794_1_981

omit h in
theorem _root_.ec51394_2794_1_1047 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 109096) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 109096) ec51394_2794_1_280 ec51394_2794_1_981 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 109096) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 109096) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 109096) ec51394_2794_1_280 ec51394_2794_1_981) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec51394_2794_1_280 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 109096) ec51394_2794_1_280 ec51394_2794_1_981

omit h in
theorem _root_.ec51394_2794_1_1048 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 78376) ec51394_2794_1_315 ec51394_2794_1_986 ec51394_2794_1_315 ec51394_2794_1_986 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 78376) ec51394_2794_1_315 ec51394_2794_1_986

omit h in
theorem _root_.ec51394_2794_1_1050 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 109096) ec51394_2794_1_280 ec51394_2794_1_981 ec51394_2794_1_280 ec51394_2794_1_981 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 109096) ec51394_2794_1_280 ec51394_2794_1_981

omit h in
theorem _root_.ec51394_2794_1_1051 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 78376) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 78376) ec51394_2794_1_315 ec51394_2794_1_986 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 78376) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 78376) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 78376) ec51394_2794_1_315 ec51394_2794_1_986) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec51394_2794_1_315 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 78376) ec51394_2794_1_315 ec51394_2794_1_986

omit h in
theorem _root_.ec51394_2794_1_1053 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18130000) ec51394_2794_1_289 ec51394_2794_1_983 ec51394_2794_1_289 ec51394_2794_1_983 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 18130000) ec51394_2794_1_289 ec51394_2794_1_983

omit h in
theorem _root_.ec51394_2794_1_1054 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18130000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18130000) ec51394_2794_1_289 ec51394_2794_1_983 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18130000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18130000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18130000) ec51394_2794_1_289 ec51394_2794_1_983) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec51394_2794_1_289 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 18130000) ec51394_2794_1_289 ec51394_2794_1_983

omit h in
theorem _root_.ec51394_2794_1_1056 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 78376) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 78376) ec51394_2794_1_315 ec51394_2794_1_986 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 78376) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 78376) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 78376) ec51394_2794_1_315 ec51394_2794_1_986) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec51394_2794_1_315 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 78376) ec51394_2794_1_315 ec51394_2794_1_986

omit h in
theorem _root_.ec51394_2794_1_1057 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 78376) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 78376) ec51394_2794_1_315 ec51394_2794_1_986 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 78376) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 78376) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 78376) ec51394_2794_1_315 ec51394_2794_1_986 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 78376) ec51394_2794_1_315 ec51394_2794_1_986

omit h in
theorem _root_.ec51394_2794_1_1058 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18130000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18130000) ec51394_2794_1_289 ec51394_2794_1_983 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18130000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18130000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18130000) ec51394_2794_1_289 ec51394_2794_1_983 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 18130000) ec51394_2794_1_289 ec51394_2794_1_983

omit h in
theorem _root_.ec51394_2794_1_1060 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18130000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18130000) ec51394_2794_1_289 ec51394_2794_1_983 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18130000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18130000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18130000) ec51394_2794_1_289 ec51394_2794_1_983) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec51394_2794_1_289 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 18130000) ec51394_2794_1_289 ec51394_2794_1_983

omit h in
theorem _root_.ec51394_2794_1_1061 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec51394_2794_1_1052 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec51394_2794_1_1052 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec51394_2794_1_1052 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec51394_2794_1_1052

omit h in
theorem _root_.ec51394_2794_1_1062 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec51394_2794_1_1059 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec51394_2794_1_1059 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec51394_2794_1_1059

omit h in
theorem _root_.ec51394_2794_1_1063 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_2794_1_1055 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_2794_1_1055 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec51394_2794_1_1055

omit h in
theorem _root_.ec51394_2794_1_1064 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec51394_2794_1_1055 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec51394_2794_1_1055 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec51394_2794_1_1055 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec51394_2794_1_1055

omit h in
theorem _root_.ec51394_2794_1_1065 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_2794_1_1055 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_2794_1_1055 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec51394_2794_1_1055

omit h in
theorem _root_.ec51394_2794_1_1066 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_2794_1_1059 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_2794_1_1059 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec51394_2794_1_1059

omit h in
theorem _root_.ec51394_2794_1_1067 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec51394_2794_1_1052 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec51394_2794_1_1052 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec51394_2794_1_1052

omit h in
theorem _root_.ec51394_2794_1_1068 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_2794_1_1055 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_2794_1_1055 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec51394_2794_1_1055 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec51394_2794_1_1055

omit h in
theorem _root_.ec51394_2794_1_1069 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_2794_1_1052 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_2794_1_1052 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec51394_2794_1_1052

omit h in
theorem _root_.ec51394_2794_1_1070 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_2794_1_1059 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_2794_1_1059 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec51394_2794_1_1059

omit h in
theorem _root_.ec51394_2794_1_1071 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_2794_1_1052 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_2794_1_1052 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec51394_2794_1_1052 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec51394_2794_1_1052

omit h in
theorem _root_.ec51394_2794_1_1072 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_2794_1_1052 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_2794_1_1052 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec51394_2794_1_1052

omit h in
theorem _root_.ec51394_2794_1_1073 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec51394_2794_1_1059 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec51394_2794_1_1059 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec51394_2794_1_1059 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec51394_2794_1_1059

omit h in
theorem _root_.ec51394_2794_1_1074 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec51394_2794_1_1055 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec51394_2794_1_1055 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec51394_2794_1_1055

omit h in
theorem _root_.ec51394_2794_1_1075 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_2794_1_1059 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_2794_1_1059 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec51394_2794_1_1059 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec51394_2794_1_1059

omit h in
theorem _root_.ec51394_2794_1_1077 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec51394_2794_1_165 ec51394_2794_1_1007 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec51394_2794_1_165 ec51394_2794_1_1007 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1076) ec51394_2794_1_165 ec51394_2794_1_1007

omit h in
theorem _root_.ec51394_2794_1_1078 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50700) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50700) ec51394_2794_1_157 ec51394_2794_1_1008 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50700) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50700) ec51394_2794_1_157 ec51394_2794_1_1008 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 50700) ec51394_2794_1_157 ec51394_2794_1_1008

omit h in
theorem _root_.ec51394_2794_1_1079 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec51394_2794_1_165 ec51394_2794_1_1007 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec51394_2794_1_165 ec51394_2794_1_1007) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec51394_2794_1_165 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1076) ec51394_2794_1_165 ec51394_2794_1_1007

omit h in
theorem _root_.ec51394_2794_1_1080 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec51394_2794_1_165 ec51394_2794_1_1007 ec51394_2794_1_165 ec51394_2794_1_1007 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1076) ec51394_2794_1_165 ec51394_2794_1_1007

omit h in
theorem _root_.ec51394_2794_1_1081 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec51394_2794_1_183 ec51394_2794_1_1010 ec51394_2794_1_183 ec51394_2794_1_1010 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 503944) ec51394_2794_1_183 ec51394_2794_1_1010

omit h in
theorem _root_.ec51394_2794_1_1084 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec51394_2794_1_183 ec51394_2794_1_1010 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec51394_2794_1_183 ec51394_2794_1_1010) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec51394_2794_1_183 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 503944) ec51394_2794_1_183 ec51394_2794_1_1010

omit h in
theorem _root_.ec51394_2794_1_1085 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec51394_2794_1_147 ec51394_2794_1_1009 ec51394_2794_1_147 ec51394_2794_1_1009 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 108) ec51394_2794_1_147 ec51394_2794_1_1009

omit h in
theorem _root_.ec51394_2794_1_1087 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec51394_2794_1_147 ec51394_2794_1_1009 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec51394_2794_1_147 ec51394_2794_1_1009) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec51394_2794_1_147 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 108) ec51394_2794_1_147 ec51394_2794_1_1009

omit h in
theorem _root_.ec51394_2794_1_1088 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50700) ec51394_2794_1_157 ec51394_2794_1_1008 ec51394_2794_1_157 ec51394_2794_1_1008 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 50700) ec51394_2794_1_157 ec51394_2794_1_1008

omit h in
theorem _root_.ec51394_2794_1_1090 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50700) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50700) ec51394_2794_1_157 ec51394_2794_1_1008 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50700) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 50700) ec51394_2794_1_157 ec51394_2794_1_1008) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec51394_2794_1_157 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 50700) ec51394_2794_1_157 ec51394_2794_1_1008

omit h in
theorem _root_.ec51394_2794_1_1091 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50700) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50700) ec51394_2794_1_157 ec51394_2794_1_1008 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50700) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 50700) ec51394_2794_1_157 ec51394_2794_1_1008) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec51394_2794_1_157 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 50700) ec51394_2794_1_157 ec51394_2794_1_1008

omit h in
theorem _root_.ec51394_2794_1_1092 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec51394_2794_1_147 ec51394_2794_1_1009 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec51394_2794_1_147 ec51394_2794_1_1009) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec51394_2794_1_147 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 108) ec51394_2794_1_147 ec51394_2794_1_1009

omit h in
theorem _root_.ec51394_2794_1_1093 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec51394_2794_1_183 ec51394_2794_1_1010 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec51394_2794_1_183 ec51394_2794_1_1010 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 503944) ec51394_2794_1_183 ec51394_2794_1_1010

omit h in
theorem _root_.ec51394_2794_1_1094 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec51394_2794_1_147 ec51394_2794_1_1009 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec51394_2794_1_147 ec51394_2794_1_1009 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 108) ec51394_2794_1_147 ec51394_2794_1_1009

omit h in
theorem _root_.ec51394_2794_1_1096 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec51394_2794_1_165 ec51394_2794_1_1007 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec51394_2794_1_165 ec51394_2794_1_1007) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec51394_2794_1_165 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1076) ec51394_2794_1_165 ec51394_2794_1_1007

omit h in
theorem _root_.ec51394_2794_1_1098 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec51394_2794_1_183 ec51394_2794_1_1010 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec51394_2794_1_183 ec51394_2794_1_1010) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec51394_2794_1_183 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 503944) ec51394_2794_1_183 ec51394_2794_1_1010

omit h in
theorem _root_.ec51394_2794_1_1099 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec51394_2794_1_1095 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec51394_2794_1_1095 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec51394_2794_1_1095

omit h in
theorem _root_.ec51394_2794_1_1100 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_2794_1_1083 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_2794_1_1083 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec51394_2794_1_1083

omit h in
theorem _root_.ec51394_2794_1_1101 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_2794_1_1083 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_2794_1_1083 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec51394_2794_1_1083

omit h in
theorem _root_.ec51394_2794_1_1102 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_2794_1_1095 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_2794_1_1095 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec51394_2794_1_1095

omit h in
theorem _root_.ec51394_2794_1_1103 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_2794_1_1097 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_2794_1_1097 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec51394_2794_1_1097

omit h in
theorem _root_.ec51394_2794_1_1104 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_2794_1_1076 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_2794_1_1076 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec51394_2794_1_1076

omit h in
theorem _root_.ec51394_2794_1_1105 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec51394_2794_1_1097 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec51394_2794_1_1097 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec51394_2794_1_1097

omit h in
theorem _root_.ec51394_2794_1_1106 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_2794_1_1097 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_2794_1_1097 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec51394_2794_1_1097

omit h in
theorem _root_.ec51394_2794_1_1107 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_2794_1_1095 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_2794_1_1095 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec51394_2794_1_1095

omit h in
theorem _root_.ec51394_2794_1_1108 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_2794_1_1076 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_2794_1_1076 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec51394_2794_1_1076

omit h in
theorem _root_.ec51394_2794_1_1111 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400000004) ec51394_2794_1_86 ec51394_2794_1_1030 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 400000004) ec51394_2794_1_86 ec51394_2794_1_1030) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec51394_2794_1_86 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 400000004) ec51394_2794_1_86 ec51394_2794_1_1030

omit h in
theorem _root_.ec51394_2794_1_1112 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400000004) ec51394_2794_1_86 ec51394_2794_1_1030 ec51394_2794_1_86 ec51394_2794_1_1030 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 400000004) ec51394_2794_1_86 ec51394_2794_1_1030

omit h in
theorem _root_.ec51394_2794_1_1115 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400000004) ec51394_2794_1_86 ec51394_2794_1_1030 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 400000004) ec51394_2794_1_86 ec51394_2794_1_1030) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec51394_2794_1_86 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 400000004) ec51394_2794_1_86 ec51394_2794_1_1030

omit h in
theorem _root_.ec51394_2794_1_1128 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec51394_2794_1_924) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 100000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec51394_2794_1_924 Bool.false (nat_lit 100000000) (nat_lit 1) ec51394_2794_1_845

omit h in
theorem _root_.ec51394_2794_1_1129 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_2794_1_1059 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec51394_2794_1_139) ec51394_2794_1_376 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_2794_1_1059 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec51394_2794_1_139)) (Nat.mul n ec51394_2794_1_376) :=
  ec51394_2794_1_1070 ec51394_2794_1_139 ec51394_2794_1_376

omit h in
theorem _root_.ec51394_2794_1_1130 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5204) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5204) ec51394_2794_1_186 ec51394_2794_1_1123 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5204) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5204) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5204) ec51394_2794_1_186 ec51394_2794_1_1123) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec51394_2794_1_186 d) :=
  ec51394_2794_1_261 ec51394_2794_1_1123

omit h in
theorem _root_.ec51394_2794_1_1131 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5204) ec51394_2794_1_186 ec51394_2794_1_1123 ec51394_2794_1_186 ec51394_2794_1_1123 :=
  ec51394_2794_1_306 ec51394_2794_1_1123

omit h in
theorem _root_.ec51394_2794_1_1133 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5204) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5204) ec51394_2794_1_186 ec51394_2794_1_1123 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5204) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5204) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5204) ec51394_2794_1_186 ec51394_2794_1_1123) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec51394_2794_1_186 d) :=
  ec51394_2794_1_284 ec51394_2794_1_1123

omit h in
theorem _root_.ec51394_2794_1_1134 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5204) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5204) ec51394_2794_1_186 ec51394_2794_1_1123 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5204) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5204) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5204) ec51394_2794_1_186 ec51394_2794_1_1123 d t :=
  ec51394_2794_1_301 ec51394_2794_1_1123

omit h in
theorem _root_.ec51394_2794_1_1135 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_2794_1_1132 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_2794_1_1132 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec51394_2794_1_1132

omit h in
theorem _root_.ec51394_2794_1_1136 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_2794_1_1055 ec51394_2794_1_139 ec51394_2794_1_553 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_2794_1_1055 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec51394_2794_1_139) (Nat.mul n ec51394_2794_1_553) :=
  ec51394_2794_1_1065 ec51394_2794_1_139 ec51394_2794_1_553

omit h in
theorem _root_.ec51394_2794_1_1137 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_2794_1_1132 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_2794_1_1132 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec51394_2794_1_1132

omit h in
theorem _root_.ec51394_2794_1_1138 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_2794_1_1052 ec51394_2794_1_139 ec51394_2794_1_598 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_2794_1_1052 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec51394_2794_1_139) (Nat.mul n ec51394_2794_1_598) :=
  ec51394_2794_1_1069 ec51394_2794_1_139 ec51394_2794_1_598

omit h in
theorem _root_.ec51394_2794_1_1167 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1116576) ec51394_2794_1_185 ec51394_2794_1_873 ec51394_2794_1_105 ec51394_2794_1_767 :=
  ec51394_2794_1_965 ec51394_2794_1_105 ec51394_2794_1_61 ec51394_2794_1_767 ec51394_2794_1_950

omit h in
theorem _root_.ec51394_2794_1_1168 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23568) ec51394_2794_1_164 ec51394_2794_1_872 ec51394_2794_1_89 ec51394_2794_1_765 :=
  ec51394_2794_1_954 ec51394_2794_1_89 ec51394_2794_1_61 ec51394_2794_1_765 ec51394_2794_1_961

omit h in
theorem _root_.ec51394_2794_1_1169 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44308) ec51394_2794_1_160 ec51394_2794_1_884 ec51394_2794_1_80 ec51394_2794_1_760 :=
  ec51394_2794_1_951 ec51394_2794_1_80 ec51394_2794_1_60 ec51394_2794_1_760 ec51394_2794_1_953

omit h in
theorem _root_.ec51394_2794_1_1180 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec51394_2794_1_112 ec51394_2794_1_938 ec51394_2794_1_55 ec51394_2794_1_408 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec51394_2794_1_112 ec51394_2794_1_938 ec51394_2794_1_55 ec51394_2794_1_769 ec51394_2794_1_408 ec51394_2794_1_982

omit h in
theorem _root_.ec51394_2794_1_1190 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 109096) ec51394_2794_1_280 ec51394_2794_1_981 ec51394_2794_1_181 ec51394_2794_1_878 :=
  ec51394_2794_1_1044 ec51394_2794_1_181 ec51394_2794_1_61 ec51394_2794_1_878 ec51394_2794_1_1050

omit h in
theorem _root_.ec51394_2794_1_1191 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 78376) ec51394_2794_1_315 ec51394_2794_1_986 ec51394_2794_1_191 ec51394_2794_1_879 :=
  ec51394_2794_1_1057 ec51394_2794_1_191 ec51394_2794_1_62 ec51394_2794_1_879 ec51394_2794_1_1048

omit h in
theorem _root_.ec51394_2794_1_1192 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18130000) ec51394_2794_1_289 ec51394_2794_1_983 ec51394_2794_1_149 ec51394_2794_1_869 :=
  ec51394_2794_1_1058 ec51394_2794_1_149 ec51394_2794_1_59 ec51394_2794_1_869 ec51394_2794_1_1053

omit h in
theorem _root_.ec51394_2794_1_1197 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec51394_2794_1_147 ec51394_2794_1_1009 ec51394_2794_1_79 ec51394_2794_1_764 :=
  ec51394_2794_1_1094 ec51394_2794_1_79 ec51394_2794_1_769 ec51394_2794_1_764 ec51394_2794_1_1085

omit h in
theorem _root_.ec51394_2794_1_1198 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec51394_2794_1_165 ec51394_2794_1_1007 ec51394_2794_1_107 ec51394_2794_1_762 :=
  ec51394_2794_1_1077 ec51394_2794_1_107 ec51394_2794_1_769 ec51394_2794_1_762 ec51394_2794_1_1080

omit h in
theorem _root_.ec51394_2794_1_1199 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50700) ec51394_2794_1_157 ec51394_2794_1_1008 ec51394_2794_1_67 ec51394_2794_1_941 :=
  ec51394_2794_1_1078 ec51394_2794_1_67 ec51394_2794_1_61 ec51394_2794_1_941 ec51394_2794_1_1088

omit h in
theorem _root_.ec51394_2794_1_1200 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec51394_2794_1_183 ec51394_2794_1_1010 ec51394_2794_1_77 ec51394_2794_1_937 :=
  ec51394_2794_1_1093 ec51394_2794_1_77 ec51394_2794_1_61 ec51394_2794_1_937 ec51394_2794_1_1081

omit h in
theorem _root_.ec51394_2794_1_1201 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1116576) ec51394_2794_1_185 ec51394_2794_1_873 ec51394_2794_1_18 ec51394_2794_1_443 :=
  ec51394_2794_1_965 ec51394_2794_1_18 ec51394_2794_1_66 ec51394_2794_1_443 ec51394_2794_1_1167

omit h in
theorem _root_.ec51394_2794_1_1202 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44308) ec51394_2794_1_160 ec51394_2794_1_884 ec51394_2794_1_12 ec51394_2794_1_499 :=
  ec51394_2794_1_951 ec51394_2794_1_12 ec51394_2794_1_58 ec51394_2794_1_499 ec51394_2794_1_1169

omit h in
theorem _root_.ec51394_2794_1_1203 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23568) ec51394_2794_1_164 ec51394_2794_1_872 ec51394_2794_1_27 ec51394_2794_1_418 :=
  ec51394_2794_1_954 ec51394_2794_1_27 ec51394_2794_1_64 ec51394_2794_1_418 ec51394_2794_1_1168

omit h in
theorem _root_.ec51394_2794_1_1204 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400000004) ec51394_2794_1_86 ec51394_2794_1_1030 ec51394_2794_1_1 ec51394_2794_1_407 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 400000004) ec51394_2794_1_86 ec51394_2794_1_1030 ec51394_2794_1_1 ec51394_2794_1_924 ec51394_2794_1_407 ec51394_2794_1_1112

omit h in
theorem _root_.ec51394_2794_1_1211 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5204) ec51394_2794_1_186 ec51394_2794_1_1123 ec51394_2794_1_98 ec51394_2794_1_1042 :=
  ec51394_2794_1_1134 ec51394_2794_1_98 ec51394_2794_1_59 ec51394_2794_1_1042 ec51394_2794_1_1131

omit h in
theorem _root_.ec51394_2794_1_1212 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec51394_2794_1_165 ec51394_2794_1_1007 ec51394_2794_1_41 ec51394_2794_1_298 :=
  ec51394_2794_1_1077 ec51394_2794_1_41 ec51394_2794_1_139 ec51394_2794_1_298 ec51394_2794_1_1198

omit h in
theorem _root_.ec51394_2794_1_1213 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec51394_2794_1_147 ec51394_2794_1_1009 ec51394_2794_1_44 ec51394_2794_1_317 :=
  ec51394_2794_1_1094 ec51394_2794_1_44 ec51394_2794_1_139 ec51394_2794_1_317 ec51394_2794_1_1197

omit h in
theorem _root_.ec51394_2794_1_1214 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 109096) ec51394_2794_1_280 ec51394_2794_1_981 ec51394_2794_1_97 ec51394_2794_1_766 :=
  ec51394_2794_1_1044 ec51394_2794_1_97 ec51394_2794_1_58 ec51394_2794_1_766 ec51394_2794_1_1190

omit h in
theorem _root_.ec51394_2794_1_1215 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18130000) ec51394_2794_1_289 ec51394_2794_1_983 ec51394_2794_1_110 ec51394_2794_1_768 :=
  ec51394_2794_1_1058 ec51394_2794_1_110 ec51394_2794_1_66 ec51394_2794_1_768 ec51394_2794_1_1192

omit h in
theorem _root_.ec51394_2794_1_1216 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 78376) ec51394_2794_1_315 ec51394_2794_1_986 ec51394_2794_1_75 ec51394_2794_1_761 :=
  ec51394_2794_1_1057 ec51394_2794_1_75 ec51394_2794_1_64 ec51394_2794_1_761 ec51394_2794_1_1191

omit h in
theorem _root_.ec51394_2794_1_1219 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50700) ec51394_2794_1_157 ec51394_2794_1_1008 ec51394_2794_1_7 ec51394_2794_1_403 :=
  ec51394_2794_1_1078 ec51394_2794_1_7 ec51394_2794_1_769 ec51394_2794_1_403 ec51394_2794_1_1199

omit h in
theorem _root_.ec51394_2794_1_1220 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec51394_2794_1_183 ec51394_2794_1_1010 ec51394_2794_1_25 ec51394_2794_1_447 :=
  ec51394_2794_1_1093 ec51394_2794_1_25 ec51394_2794_1_769 ec51394_2794_1_447 ec51394_2794_1_1200

omit h in
theorem _root_.ec51394_2794_1_1224 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18130000) ec51394_2794_1_289 ec51394_2794_1_983 ec51394_2794_1_54 ec51394_2794_1_423 :=
  ec51394_2794_1_1058 ec51394_2794_1_54 ec51394_2794_1_65 ec51394_2794_1_423 ec51394_2794_1_1215

omit h in
theorem _root_.ec51394_2794_1_1225 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 78376) ec51394_2794_1_315 ec51394_2794_1_986) ec51394_2794_1_139 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec51394_2794_1_315 ec51394_2794_1_40) :=
  ec51394_2794_1_1056 ec51394_2794_1_40 ec51394_2794_1_139 ec51394_2794_1_329 ec51394_2794_1_1216

omit h in
theorem _root_.ec51394_2794_1_1226 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 109096) ec51394_2794_1_280 ec51394_2794_1_981 ec51394_2794_1_42 ec51394_2794_1_310 :=
  ec51394_2794_1_1044 ec51394_2794_1_42 ec51394_2794_1_139 ec51394_2794_1_310 ec51394_2794_1_1214

omit h in
theorem _root_.ec51394_2794_1_1227 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 109096) ec51394_2794_1_280 ec51394_2794_1_981) ec51394_2794_1_139 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec51394_2794_1_280 ec51394_2794_1_42) :=
  ec51394_2794_1_1043 ec51394_2794_1_42 ec51394_2794_1_139 ec51394_2794_1_310 ec51394_2794_1_1214

omit h in
theorem _root_.ec51394_2794_1_1228 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 78376) ec51394_2794_1_315 ec51394_2794_1_986 ec51394_2794_1_40 ec51394_2794_1_329 :=
  ec51394_2794_1_1057 ec51394_2794_1_40 ec51394_2794_1_139 ec51394_2794_1_329 ec51394_2794_1_1216

omit h in
theorem _root_.ec51394_2794_1_1229 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5204) ec51394_2794_1_186 ec51394_2794_1_1123 ec51394_2794_1_33 ec51394_2794_1_417 :=
  ec51394_2794_1_1134 ec51394_2794_1_33 ec51394_2794_1_942 ec51394_2794_1_417 ec51394_2794_1_1211

omit h in
theorem _root_.ec51394_2794_1_1231 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18130000) ec51394_2794_1_289 ec51394_2794_1_983) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec51394_2794_1_139) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec51394_2794_1_289 (nat_lit 1)) :=
  ec51394_2794_1_1060 (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18130000)) ec51394_2794_1_1224

omit h in
theorem _root_.ec51394_2794_1_1238 :
    @LT.lt Real Real.instLT ec51394_2794_1_778 ec51394_2794_1_212 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec51394_2794_1_112 ec51394_2794_1_938 (Nat.add ec51394_2794_1_387 ec51394_2794_1_333) ec51394_2794_1_778 ec51394_2794_1_212 (Nat.mul (nat_lit 10) ec51394_2794_1_271) (Nat.mul (nat_lit 7) ec51394_2794_1_190) (ec51394_2794_1_990 ec51394_2794_1_769 ec51394_2794_1_271 (nat_lit 10) (ec51394_2794_1_987 ec51394_2794_1_55 ec51394_2794_1_769 ec51394_2794_1_408 ec51394_2794_1_982)) (ec51394_2794_1_991 ec51394_2794_1_139 ec51394_2794_1_190 (nat_lit 7) (ec51394_2794_1_985 (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec51394_2794_1_1180)) (nat_lit 9) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec51394_2794_1_984 ec51394_2794_1_784 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec51394_2794_1_139) ec51394_2794_1_387 ec51394_2794_1_333 (ec51394_2794_1_991 ec51394_2794_1_769 ec51394_2794_1_260 (nat_lit 100) (ec51394_2794_1_985 ec51394_2794_1_55 ec51394_2794_1_769 ec51394_2794_1_408 ec51394_2794_1_982)) (ec51394_2794_1_990 ec51394_2794_1_139 ec51394_2794_1_192 (nat_lit 70) (ec51394_2794_1_987 (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec51394_2794_1_1180)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)

omit h in
theorem _root_.ec51394_2794_1_1240 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_2794_1_924 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 400000004) ec51394_2794_1_86 ec51394_2794_1_1030 (Nat.add ec51394_2794_1_504 ec51394_2794_1_747) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_2794_1_924 (nat_lit 0) (ec51394_2794_1_138 ec51394_2794_1_1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec51394_2794_1_1110) (ec51394_2794_1_1111 ec51394_2794_1_1 ec51394_2794_1_924 ec51394_2794_1_407 ec51394_2794_1_1112) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec51394_2794_1_1110 ec51394_2794_1_504 ec51394_2794_1_747 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec51394_2794_1_1110 ec51394_2794_1_286 Bool.true (nat_lit 99999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec51394_2794_1_1110 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_2794_1_139 (nat_lit 0) ec51394_2794_1_161 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec51394_2794_1_1110) (ec51394_2794_1_1115 (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 400000004)) ec51394_2794_1_1204) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec51394_2794_1_1110 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100000000) ec51394_2794_1_139) ec51394_2794_1_924 ec51394_2794_1_297 ec51394_2794_1_279 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec51394_2794_1_1110 ec51394_2794_1_139 ec51394_2794_1_163 (nat_lit 100000000) (ec51394_2794_1_1111 (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 400000004)) ec51394_2794_1_1204)) (ec51394_2794_1_1115 ec51394_2794_1_1 ec51394_2794_1_924 ec51394_2794_1_407 ec51394_2794_1_1112) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec51394_2794_1_924 ec51394_2794_1_139 Bool.false (nat_lit 100000000) (nat_lit 0) ec51394_2794_1_845)))

omit h in
theorem _root_.ec51394_2794_1_1241 :
    @LT.lt Real Real.instLT ec51394_2794_1_128 ec51394_2794_1_212 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 108) ec51394_2794_1_147 ec51394_2794_1_1009 (Nat.add ec51394_2794_1_840 ec51394_2794_1_814) ec51394_2794_1_128 ec51394_2794_1_212 (Nat.mul (nat_lit 10) ec51394_2794_1_327) (Nat.mul (nat_lit 7) ec51394_2794_1_441) (ec51394_2794_1_1104 ec51394_2794_1_65 ec51394_2794_1_327 (nat_lit 10) (ec51394_2794_1_1087 (nat_lit 1) ec51394_2794_1_65 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108)) ec51394_2794_1_1213)) (ec51394_2794_1_1108 ec51394_2794_1_139 ec51394_2794_1_441 (nat_lit 7) (ec51394_2794_1_1092 ec51394_2794_1_44 ec51394_2794_1_139 ec51394_2794_1_317 ec51394_2794_1_1197)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec51394_2794_1_1076 ec51394_2794_1_840 ec51394_2794_1_814 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec51394_2794_1_1076 ec51394_2794_1_778 ec51394_2794_1_212 ec51394_2794_1_648 ec51394_2794_1_590 (ec51394_2794_1_1108 ec51394_2794_1_769 ec51394_2794_1_529 (nat_lit 10) (ec51394_2794_1_1092 ec51394_2794_1_79 ec51394_2794_1_769 ec51394_2794_1_764 ec51394_2794_1_1085)) (ec51394_2794_1_1104 ec51394_2794_1_139 ec51394_2794_1_483 (nat_lit 7) (ec51394_2794_1_1087 ec51394_2794_1_44 ec51394_2794_1_139 ec51394_2794_1_317 ec51394_2794_1_1197)) ec51394_2794_1_1238) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec51394_2794_1_1076 ec51394_2794_1_779 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq ec51394_2794_1_1076 ec51394_2794_1_65 ec51394_2794_1_769 ec51394_2794_1_303 ec51394_2794_1_539 (ec51394_2794_1_1092 (nat_lit 1) ec51394_2794_1_65 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108)) ec51394_2794_1_1213) (ec51394_2794_1_1087 ec51394_2794_1_79 ec51394_2794_1_769 ec51394_2794_1_764 ec51394_2794_1_1085) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))))

omit h in
theorem _root_.ec51394_2794_1_1242 :
    @LT.lt Real Real.instLT ec51394_2794_1_144 ec51394_2794_1_243 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 50700) ec51394_2794_1_157 ec51394_2794_1_1008 (Nat.add ec51394_2794_1_832 ec51394_2794_1_886) ec51394_2794_1_144 ec51394_2794_1_243 (Nat.mul (nat_lit 512) ec51394_2794_1_613) (Nat.mul (nat_lit 833) ec51394_2794_1_320) (ec51394_2794_1_1107 ec51394_2794_1_61 ec51394_2794_1_613 (nat_lit 512) (ec51394_2794_1_1091 ec51394_2794_1_67 ec51394_2794_1_61 ec51394_2794_1_941 ec51394_2794_1_1088)) (ec51394_2794_1_1102 ec51394_2794_1_139 ec51394_2794_1_320 (nat_lit 833) (ec51394_2794_1_1090 (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 50700)) ec51394_2794_1_1219)) (nat_lit 4) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec51394_2794_1_1095 ec51394_2794_1_832 ec51394_2794_1_886 Bool.true Bool.false (ec51394_2794_1_1099 ec51394_2794_1_803 Bool.true (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec51394_2794_1_1095 ec51394_2794_1_778 ec51394_2794_1_212 ec51394_2794_1_523 ec51394_2794_1_498 (ec51394_2794_1_1102 ec51394_2794_1_769 ec51394_2794_1_453 (nat_lit 10) (ec51394_2794_1_1090 ec51394_2794_1_7 ec51394_2794_1_769 ec51394_2794_1_403 ec51394_2794_1_1199)) (ec51394_2794_1_1107 ec51394_2794_1_139 ec51394_2794_1_319 (nat_lit 7) (ec51394_2794_1_1091 (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 50700)) ec51394_2794_1_1219)) ec51394_2794_1_1238)) (ec51394_2794_1_1099 ec51394_2794_1_843 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec51394_2794_1_1095 ec51394_2794_1_127 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec51394_2794_1_769) ec51394_2794_1_661 ec51394_2794_1_595 (ec51394_2794_1_1102 ec51394_2794_1_61 ec51394_2794_1_541 (nat_lit 256) (ec51394_2794_1_1090 ec51394_2794_1_67 ec51394_2794_1_61 ec51394_2794_1_941 ec51394_2794_1_1088)) (ec51394_2794_1_1107 ec51394_2794_1_769 ec51394_2794_1_375 (nat_lit 595) (ec51394_2794_1_1091 ec51394_2794_1_7 ec51394_2794_1_769 ec51394_2794_1_403 ec51394_2794_1_1199)) ec51394_2794_1_513.2)))

omit h in
theorem _root_.ec51394_2794_1_1243 :
    @LT.lt Real Real.instLT ec51394_2794_1_335 ec51394_2794_1_118 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 44308) ec51394_2794_1_160 ec51394_2794_1_884 (Nat.add ec51394_2794_1_802 ec51394_2794_1_833) ec51394_2794_1_335 ec51394_2794_1_118 (Nat.mul (nat_lit 5957) ec51394_2794_1_340) (Nat.mul (nat_lit 2560) ec51394_2794_1_533) (ec51394_2794_1_966 ec51394_2794_1_139 ec51394_2794_1_340 (nat_lit 5957) (ec51394_2794_1_963 (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44308)) ec51394_2794_1_1202)) (ec51394_2794_1_966 ec51394_2794_1_60 ec51394_2794_1_533 (nat_lit 2560) (ec51394_2794_1_963 ec51394_2794_1_80 ec51394_2794_1_60 ec51394_2794_1_760 ec51394_2794_1_953)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec51394_2794_1_958 ec51394_2794_1_802 ec51394_2794_1_833 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec51394_2794_1_958 ec51394_2794_1_130 ec51394_2794_1_213 ec51394_2794_1_619 ec51394_2794_1_382 (ec51394_2794_1_966 ec51394_2794_1_58 ec51394_2794_1_422 (nat_lit 2560) (ec51394_2794_1_963 ec51394_2794_1_12 ec51394_2794_1_58 ec51394_2794_1_499 ec51394_2794_1_1169)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec51394_2794_1_958 ec51394_2794_1_139 ec51394_2794_1_328 (nat_lit 5957) (ec51394_2794_1_962 (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44308)) ec51394_2794_1_1202)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 109096) ec51394_2794_1_280 ec51394_2794_1_981 (Nat.add ec51394_2794_1_892 ec51394_2794_1_1156) ec51394_2794_1_130 ec51394_2794_1_213 (Nat.mul (nat_lit 2560) ec51394_2794_1_654) (Nat.mul (nat_lit 5957) ec51394_2794_1_593) (ec51394_2794_1_1069 ec51394_2794_1_58 ec51394_2794_1_654 (nat_lit 2560) (ec51394_2794_1_1043 ec51394_2794_1_97 ec51394_2794_1_58 ec51394_2794_1_766 ec51394_2794_1_1190)) (ec51394_2794_1_1072 ec51394_2794_1_139 ec51394_2794_1_593 (nat_lit 5957) (ec51394_2794_1_1047 ec51394_2794_1_42 ec51394_2794_1_139 ec51394_2794_1_310 ec51394_2794_1_1214)) (nat_lit 1) (@Eq.refl Bool Bool.true) (ec51394_2794_1_1061 ec51394_2794_1_892 ec51394_2794_1_1156 Bool.true Bool.true (ec51394_2794_1_1067 ec51394_2794_1_841 Bool.true (nat_lit 511) (ec51394_2794_1_1071 ec51394_2794_1_128 ec51394_2794_1_212 ec51394_2794_1_546 ec51394_2794_1_662 (ec51394_2794_1_1072 ec51394_2794_1_65 ec51394_2794_1_373 (nat_lit 10) (ec51394_2794_1_1047 (nat_lit 1) ec51394_2794_1_65 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 109096)) ec51394_2794_1_1226)) (ec51394_2794_1_1138 (nat_lit 7) ec51394_2794_1_1227) ec51394_2794_1_1241)) (ec51394_2794_1_1061 ec51394_2794_1_945 ec51394_2794_1_1014 Bool.true Bool.false (ec51394_2794_1_1067 ec51394_2794_1_918 Bool.true (nat_lit 9) (ec51394_2794_1_1071 ec51394_2794_1_144 ec51394_2794_1_243 ec51394_2794_1_757 ec51394_2794_1_652 (ec51394_2794_1_1072 ec51394_2794_1_61 ec51394_2794_1_716 (nat_lit 512) (ec51394_2794_1_1047 ec51394_2794_1_181 ec51394_2794_1_61 ec51394_2794_1_878 ec51394_2794_1_1050)) (ec51394_2794_1_1138 (nat_lit 833) ec51394_2794_1_1227) ec51394_2794_1_1242)) (ec51394_2794_1_1067 ec51394_2794_1_999 Bool.false (nat_lit 5119) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq ec51394_2794_1_1052 ec51394_2794_1_58 ec51394_2794_1_377 ec51394_2794_1_684 ec51394_2794_1_875 (ec51394_2794_1_1047 ec51394_2794_1_97 ec51394_2794_1_58 ec51394_2794_1_766 ec51394_2794_1_1190) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP ec51394_2794_1_1052 ec51394_2794_1_119 ec51394_2794_1_61 ec51394_2794_1_577 ec51394_2794_1_698 (ec51394_2794_1_1069 ec51394_2794_1_65 ec51394_2794_1_501 (nat_lit 1) (ec51394_2794_1_1043 (nat_lit 1) ec51394_2794_1_65 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 109096)) ec51394_2794_1_1226)) (ec51394_2794_1_1043 ec51394_2794_1_181 ec51394_2794_1_61 ec51394_2794_1_878 ec51394_2794_1_1050)) ec51394_2794_1_505)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec51394_2794_1_958 ec51394_2794_1_795 Bool.false (nat_lit 2559) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec51394_2794_1_958 ec51394_2794_1_91 ec51394_2794_1_60 ec51394_2794_1_456 ec51394_2794_1_614 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM ec51394_2794_1_958 ec51394_2794_1_58 ec51394_2794_1_456 (ec51394_2794_1_962 ec51394_2794_1_12 ec51394_2794_1_58 ec51394_2794_1_499 ec51394_2794_1_1169)) (ec51394_2794_1_962 ec51394_2794_1_80 ec51394_2794_1_60 ec51394_2794_1_760 ec51394_2794_1_953) ec51394_2794_1_4)))

omit h in
theorem _root_.ec51394_2794_1_1244 :
    @LT.lt Real Real.instLT ec51394_2794_1_145 ec51394_2794_1_213 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 78376) ec51394_2794_1_315 ec51394_2794_1_986 (Nat.add ec51394_2794_1_887 ec51394_2794_1_1150) ec51394_2794_1_145 ec51394_2794_1_213 (Nat.mul (nat_lit 640) ec51394_2794_1_728) (Nat.mul (nat_lit 5957) ec51394_2794_1_580) (ec51394_2794_1_1065 ec51394_2794_1_62 ec51394_2794_1_728 (nat_lit 640) (ec51394_2794_1_1056 ec51394_2794_1_191 ec51394_2794_1_62 ec51394_2794_1_879 ec51394_2794_1_1048)) (ec51394_2794_1_1063 ec51394_2794_1_139 ec51394_2794_1_580 (nat_lit 5957) (ec51394_2794_1_1051 ec51394_2794_1_40 ec51394_2794_1_139 ec51394_2794_1_329 ec51394_2794_1_1216)) (nat_lit 1) (@Eq.refl Bool Bool.true) (ec51394_2794_1_1064 ec51394_2794_1_887 ec51394_2794_1_1150 Bool.true Bool.true (ec51394_2794_1_1074 ec51394_2794_1_846 Bool.true (nat_lit 511) (ec51394_2794_1_1068 ec51394_2794_1_128 ec51394_2794_1_212 ec51394_2794_1_569 ec51394_2794_1_683 (ec51394_2794_1_1063 ec51394_2794_1_65 ec51394_2794_1_485 (nat_lit 10) (ec51394_2794_1_1051 (nat_lit 1) ec51394_2794_1_65 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 78376)) ec51394_2794_1_1228)) (ec51394_2794_1_1136 (nat_lit 7) ec51394_2794_1_1225) ec51394_2794_1_1241)) (ec51394_2794_1_1064 ec51394_2794_1_929 ec51394_2794_1_1017 Bool.true Bool.false (ec51394_2794_1_1074 ec51394_2794_1_903 Bool.true (nat_lit 9) (ec51394_2794_1_1068 ec51394_2794_1_125 ec51394_2794_1_243 ec51394_2794_1_700 ec51394_2794_1_685 (ec51394_2794_1_1063 ec51394_2794_1_64 ec51394_2794_1_670 (nat_lit 128) (ec51394_2794_1_1051 ec51394_2794_1_75 ec51394_2794_1_64 ec51394_2794_1_761 ec51394_2794_1_1191)) (ec51394_2794_1_1136 (nat_lit 833) ec51394_2794_1_1225) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 23568) ec51394_2794_1_164 ec51394_2794_1_872 (Nat.add ec51394_2794_1_852 ec51394_2794_1_860) ec51394_2794_1_125 ec51394_2794_1_243 (Nat.mul (nat_lit 128) ec51394_2794_1_482) (Nat.mul (nat_lit 833) ec51394_2794_1_287) (ec51394_2794_1_968 ec51394_2794_1_64 ec51394_2794_1_482 (nat_lit 128) (ec51394_2794_1_957 ec51394_2794_1_27 ec51394_2794_1_64 ec51394_2794_1_418 ec51394_2794_1_1168)) (ec51394_2794_1_969 ec51394_2794_1_139 ec51394_2794_1_287 (nat_lit 833) (ec51394_2794_1_959 (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 23568)) ec51394_2794_1_1203)) (nat_lit 3) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec51394_2794_1_960 ec51394_2794_1_852 ec51394_2794_1_860 Bool.true Bool.false (ec51394_2794_1_967 ec51394_2794_1_826 Bool.true (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec51394_2794_1_960 ec51394_2794_1_144 ec51394_2794_1_243 ec51394_2794_1_663 ec51394_2794_1_462 (ec51394_2794_1_969 ec51394_2794_1_61 ec51394_2794_1_516 (nat_lit 512) (ec51394_2794_1_959 ec51394_2794_1_89 ec51394_2794_1_61 ec51394_2794_1_765 ec51394_2794_1_961)) (ec51394_2794_1_968 ec51394_2794_1_139 ec51394_2794_1_274 (nat_lit 833) (ec51394_2794_1_957 (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 23568)) ec51394_2794_1_1203)) ec51394_2794_1_1242)) (ec51394_2794_1_967 ec51394_2794_1_822 Bool.false (nat_lit 511) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq ec51394_2794_1_960 ec51394_2794_1_64 ec51394_2794_1_124 ec51394_2794_1_434 ec51394_2794_1_678 (ec51394_2794_1_959 ec51394_2794_1_27 ec51394_2794_1_64 ec51394_2794_1_418 ec51394_2794_1_1168) (ec51394_2794_1_968 ec51394_2794_1_61 ec51394_2794_1_570 (nat_lit 4) (ec51394_2794_1_957 ec51394_2794_1_89 ec51394_2794_1_61 ec51394_2794_1_765 ec51394_2794_1_961)) ec51394_2794_1_228)))))) (ec51394_2794_1_1074 ec51394_2794_1_1000 Bool.false (nat_lit 1279) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq ec51394_2794_1_1055 ec51394_2794_1_62 ec51394_2794_1_397 ec51394_2794_1_702 ec51394_2794_1_847 (ec51394_2794_1_1051 ec51394_2794_1_191 ec51394_2794_1_62 ec51394_2794_1_879 ec51394_2794_1_1048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP ec51394_2794_1_1055 ec51394_2794_1_143 ec51394_2794_1_64 ec51394_2794_1_524 ec51394_2794_1_676 (ec51394_2794_1_1065 ec51394_2794_1_65 ec51394_2794_1_383 (nat_lit 4) (ec51394_2794_1_1056 (nat_lit 1) ec51394_2794_1_65 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 78376)) ec51394_2794_1_1228)) (ec51394_2794_1_1056 ec51394_2794_1_75 ec51394_2794_1_64 ec51394_2794_1_761 ec51394_2794_1_1191)) ec51394_2794_1_508))))

set_option maxRecDepth 4000000 in
theorem fan : 10000 * Real.log p.W ^ 2 ≤ step p := by
  exact (let cse_0 := @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p;
let cse_1 := Real.log cse_0;
let cse_2 := ec51394_2794_1_510 cse_0 ec51394_2794_1_73;
let cse_3 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_0;
let cse_4 := Real.log cse_2;
let cse_5 := ec51394_2794_1_510 cse_1 ec51394_2794_1_76;
let cse_6 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_2;
let cse_7 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_3;
let cse_8 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5000) cse_3;
let cse_9 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 625) cse_3;
let cse_10 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le cse_6;
let cse_11 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe cse_6;
let cse_12 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_5;
let cse_13 := ec51394_2794_1_155 cse_5 ec51394_2794_1_773;
let cse_14 := ec51394_2794_1_510 cse_4 ec51394_2794_1_108;
let cse_15 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2251799813687748) ec51394_2794_1_22 cse_3 ec51394_2794_1_421;
let cse_16 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) cse_7;
let cse_17 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) cse_7;
let cse_18 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_6;
let cse_19 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) cse_7;
let cse_20 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8796093024708) ec51394_2794_1_23 cse_3 ec51394_2794_1_374;
let cse_21 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_12 ec51394_2794_1_60;
let cse_22 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_13;
let cse_23 := OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec51394_2794_1_924 cse_3 h ec51394_2794_1_1240;
let cse_24 := OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_2794_1_924 cse_3 ec51394_2794_1_1240 h;
let cse_25 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_14;
let cse_26 := ec51394_2794_1_16 cse_7 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5204));
let cse_27 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) cse_12;
let cse_28 := ec51394_2794_1_155 ec51394_2794_1_743 cse_14;
let cse_29 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 25) cse_12;
let cse_30 := (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false cse_1 ec51394_2794_1_76 (@Eq.refl Bool Bool.true)).2;
let cse_31 := (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false cse_0 ec51394_2794_1_73 (@Eq.refl Bool Bool.true)).2.2.1;
let cse_32 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20048) ec51394_2794_1_21 cse_7 ec51394_2794_1_459;
let cse_33 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1024) cse_18;
let cse_34 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29441003541640464863232) ec51394_2794_1_26 cse_6 ec51394_2794_1_478;
let cse_35 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36224) ec51394_2794_1_8 cse_7 ec51394_2794_1_496;
let cse_36 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) cse_18;
let cse_37 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 70368744197668) ec51394_2794_1_50 cse_6 ec51394_2794_1_428;
let cse_38 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18014398509501988) ec51394_2794_1_39 cse_6 ec51394_2794_1_388;
let cse_39 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 25600) cse_18;
let cse_40 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45056) ec51394_2794_1_36 cse_7 ec51394_2794_1_394;
let cse_41 := cse_30.2.1;
let cse_42 := ec51394_2794_1_99 ec51394_2794_1_139 cse_26;
let cse_43 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 8796093024708) ec51394_2794_1_81 cse_20;
let cse_44 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2251799813687748) ec51394_2794_1_70 cse_15;
let cse_45 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20004) (nat_lit 1) cse_6 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20004));
let cse_46 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12800) cse_22;
let cse_47 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2251799813687748) ec51394_2794_1_70 cse_15;
let cse_48 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8796093024708) ec51394_2794_1_81 cse_20;
let cse_49 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_25 ec51394_2794_1_62;
let cse_50 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 8796093024708) ec51394_2794_1_81 cse_20;
let cse_51 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27164) (nat_lit 1) cse_7 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 27164));
let cse_52 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4904172) ec51394_2794_1_674 cse_12 ec51394_2794_1_1171;
let cse_53 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12800) cse_25;
let cse_54 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21756) (nat_lit 1) cse_7 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 21756));
let cse_55 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2251799813687748) ec51394_2794_1_70 cse_15;
let cse_56 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_28;
let cse_57 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2251799813687748) ec51394_2794_1_70 cse_15;
let cse_58 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2560) cse_22;
let cse_59 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8796093024708) ec51394_2794_1_81 cse_20;
let cse_60 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 512) cse_25;
let cse_61 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT cse_57;
let cse_62 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 93145720) ec51394_2794_1_170 cse_18 ec51394_2794_1_1031;
let cse_63 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 116738680) ec51394_2794_1_158 cse_18 ec51394_2794_1_1033;
let cse_64 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1) cse_13 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44));
let cse_65 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP cse_59;
let cse_66 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT cse_59;
let cse_67 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP cse_57;
let cse_68 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3147320) ec51394_2794_1_156 cse_18 ec51394_2794_1_1029;
let cse_69 := (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false cse_4 ec51394_2794_1_108 (@Eq.refl Bool Bool.true)).2.2.1;
let cse_70 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22671360) ec51394_2794_1_15 cse_22 ec51394_2794_1_502;
let cse_71 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28323840) ec51394_2794_1_49 cse_22 ec51394_2794_1_438;
let cse_72 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12503040) ec51394_2794_1_6 cse_22 ec51394_2794_1_389;
let cse_73 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5069068) ec51394_2794_1_2 cse_25 ec51394_2794_1_402;
let cse_74 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 132460) ec51394_2794_1_57 cse_25 ec51394_2794_1_385;
let cse_75 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2560) cse_56;
let cse_76 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 747372) ec51394_2794_1_14 cse_22 ec51394_2794_1_461;
let cse_77 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484871680) ec51394_2794_1_13 cse_25 ec51394_2794_1_460;
let cse_78 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12800) cse_56;
let cse_79 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3938572) ec51394_2794_1_45 cse_25 ec51394_2794_1_411;
let cse_80 := ec51394_2794_1_150 ec51394_2794_1_942 cse_42;
let cse_81 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4363932) ec51394_2794_1_20 cse_22 ec51394_2794_1_475;
let cse_82 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5494428) ec51394_2794_1_56 cse_22 ec51394_2794_1_476;
let cse_83 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2825684480) ec51394_2794_1_5 cse_25 ec51394_2794_1_448;
let cse_84 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3549201920) ec51394_2794_1_35 cse_25 ec51394_2794_1_457;
let cse_85 := ec51394_2794_1_292 cse_80;
let cse_86 := ec51394_2794_1_284 cse_80;
let cse_87 := ec51394_2794_1_306 cse_80;
let cse_88 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) (nat_lit 1) cse_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004));
let cse_89 := ec51394_2794_1_261 cse_80;
let cse_90 := ec51394_2794_1_301 cse_80;
let cse_91 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec51394_2794_1_743 cse_14 Bool.false (nat_lit 10000) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10000));
let cse_92 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21756) ec51394_2794_1_0 ec51394_2794_1_139 cse_54;
let cse_93 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 93145720) ec51394_2794_1_314 cse_62;
let cse_94 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3147320) ec51394_2794_1_339 cse_68;
let cse_95 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM cse_85;
let cse_96 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 3147320) ec51394_2794_1_339 cse_68;
let cse_97 := @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) cse_5 ec51394_2794_1_739;
let cse_98 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 3147320) ec51394_2794_1_339 cse_68;
let cse_99 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 116738680) ec51394_2794_1_285 cse_63;
let cse_100 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 93145720) ec51394_2794_1_314 cse_62;
let cse_101 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 93145720) ec51394_2794_1_314 cse_62;
let cse_102 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP cse_85;
let cse_103 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 3147320) ec51394_2794_1_339 cse_68;
let cse_104 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 116738680) ec51394_2794_1_285 cse_63;
let cse_105 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 93145720) ec51394_2794_1_314 cse_62;
let cse_106 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 93145720) ec51394_2794_1_314 cse_62;
let cse_107 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27164) ec51394_2794_1_38 ec51394_2794_1_139 cse_51;
let cse_108 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 116738680) ec51394_2794_1_285 cse_63;
let cse_109 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 116738680) ec51394_2794_1_285 cse_63;
let cse_110 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116738680) ec51394_2794_1_285 cse_63;
let cse_111 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 3147320) ec51394_2794_1_339 cse_68;
let cse_112 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT cse_94;
let cse_113 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP cse_110;
let cse_114 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM cse_94;
let cse_115 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP cse_94;
let cse_116 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul cse_110;
let cse_117 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT cse_106;
let cse_118 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul cse_94;
let cse_119 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_110;
let cse_120 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_94;
let cse_121 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT cse_110;
let cse_122 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul cse_106;
let cse_123 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP cse_106;
let cse_124 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_106;
let cse_125 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM cse_110;
let cse_126 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM cse_106;
let cse_127 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28323840) ec51394_2794_1_82 ec51394_2794_1_60 cse_71;
let cse_128 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22671360) ec51394_2794_1_101 ec51394_2794_1_60 cse_70;
let cse_129 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12503040) ec51394_2794_1_84 ec51394_2794_1_60 cse_72;
let cse_130 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right cse_5 ec51394_2794_1_773 Bool.false (nat_lit 1) (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec51394_2794_1_739 Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10)));
let cse_131 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18014398509501988) ec51394_2794_1_72 cse_3 cse_38;
let cse_132 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 70368744197668) ec51394_2794_1_109 cse_3 cse_37;
let cse_133 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29441003541640464863232) ec51394_2794_1_113 cse_3 cse_34;
let cse_134 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20004) ec51394_2794_1_19 cse_3 cse_45;
let cse_135 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27164) ec51394_2794_1_95 ec51394_2794_1_225 cse_107;
let cse_136 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21756) ec51394_2794_1_85 ec51394_2794_1_225 cse_92;
let cse_137 := cse_30.1 cse_24;
let cse_138 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45056) ec51394_2794_1_111 cse_12 cse_40;
let cse_139 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 29441003541640464863232) ec51394_2794_1_180 cse_133;
let cse_140 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 70368744197668) ec51394_2794_1_168 cse_132;
let cse_141 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 29441003541640464863232) ec51394_2794_1_180 cse_133;
let cse_142 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 29441003541640464863232) ec51394_2794_1_180 cse_133;
let cse_143 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 18014398509501988) ec51394_2794_1_151 cse_131;
let cse_144 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4904172) ec51394_2794_1_710 cse_7 cse_52;
let cse_145 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 18014398509501988) ec51394_2794_1_151 cse_131;
let cse_146 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18014398509501988) ec51394_2794_1_151 cse_131;
let cse_147 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 70368744197668) ec51394_2794_1_168 cse_132;
let cse_148 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 70368744197668) ec51394_2794_1_168 cse_132;
let cse_149 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20048) ec51394_2794_1_115 cse_12 cse_32;
let cse_150 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 70368744197668) ec51394_2794_1_168 cse_132;
let cse_151 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 29441003541640464863232) ec51394_2794_1_180 cse_133;
let cse_152 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 18014398509501988) ec51394_2794_1_151 cse_131;
let cse_153 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36224) ec51394_2794_1_68 cse_12 cse_35;
let cse_154 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) ec51394_2794_1_53 cse_5 cse_64;
let cse_155 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 18014398509501988) ec51394_2794_1_151 cse_131;
let cse_156 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29441003541640464863232) ec51394_2794_1_180 cse_133;
let cse_157 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 70368744197668) ec51394_2794_1_168 cse_132;
let cse_158 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20004) ec51394_2794_1_103 cse_134;
let cse_159 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM cse_146;
let cse_160 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM cse_157;
let cse_161 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP cse_146;
let cse_162 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul cse_156;
let cse_163 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 20004) ec51394_2794_1_103 cse_134;
let cse_164 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM cse_156;
let cse_165 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 20004) ec51394_2794_1_103 cse_134;
let cse_166 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_156;
let cse_167 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 20004) ec51394_2794_1_103 cse_134;
let cse_168 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT cse_156;
let cse_169 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP cse_157;
let cse_170 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27164) ec51394_2794_1_184 ec51394_2794_1_769 cse_135;
let cse_171 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21756) ec51394_2794_1_179 ec51394_2794_1_769 cse_136;
let cse_172 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45056) ec51394_2794_1_172 cse_138;
let cse_173 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 20048) ec51394_2794_1_195 cse_149;
let cse_174 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 20048) ec51394_2794_1_195 cse_149;
let cse_175 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 45056) ec51394_2794_1_172 cse_138;
let cse_176 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 36224) ec51394_2794_1_171 cse_153;
let cse_177 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec51394_2794_1_93 cse_154;
let cse_178 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 20048) ec51394_2794_1_195 cse_149;
let cse_179 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 36224) ec51394_2794_1_171 cse_153;
let cse_180 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 36224) ec51394_2794_1_171 cse_153;
let cse_181 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 45056) ec51394_2794_1_172 cse_138;
let cse_182 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 44) ec51394_2794_1_93 cse_154;
let cse_183 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 36224) ec51394_2794_1_171 cse_153;
let cse_184 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 45056) ec51394_2794_1_172 cse_138;
let cse_185 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 44) ec51394_2794_1_93 cse_154;
let cse_186 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 45056) ec51394_2794_1_172 cse_138;
let cse_187 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 44) ec51394_2794_1_93 cse_154;
let cse_188 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36224) ec51394_2794_1_171 cse_153;
let cse_189 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 20048) ec51394_2794_1_195 cse_149;
let cse_190 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20048) ec51394_2794_1_195 cse_149;
let cse_191 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP cse_188;
let cse_192 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) ec51394_2794_1_24 cse_14 cse_88;
let cse_193 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP cse_190;
let cse_194 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP cse_177;
let cse_195 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP cse_172;
let cse_196 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul cse_190;
let cse_197 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM cse_172;
let cse_198 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM cse_188;
let cse_199 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM cse_177;
let cse_200 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3938572) ec51394_2794_1_71 cse_18 cse_79;
let cse_201 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul cse_188;
let cse_202 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul cse_172;
let cse_203 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5069068) ec51394_2794_1_87 cse_18 cse_73;
let cse_204 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM cse_190;
let cse_205 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 132460) ec51394_2794_1_96 cse_18 cse_74;
let cse_206 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 21756) ec51394_2794_1_268 cse_171;
let cse_207 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27164) ec51394_2794_1_344 cse_170;
let cse_208 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 21756) ec51394_2794_1_268 cse_171;
let cse_209 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 27164) ec51394_2794_1_344 cse_170;
let cse_210 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 27164) ec51394_2794_1_344 cse_170;
let cse_211 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 27164) ec51394_2794_1_344 cse_170;
let cse_212 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 21756) ec51394_2794_1_268 cse_171;
let cse_213 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 21756) ec51394_2794_1_268 cse_171;
let cse_214 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21756) ec51394_2794_1_268 cse_171;
let cse_215 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 27164) ec51394_2794_1_344 cse_170;
let cse_216 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul cse_207;
let cse_217 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP cse_214;
let cse_218 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT cse_207;
let cse_219 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP cse_207;
let cse_220 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_177 ec51394_2794_1_392 ec51394_2794_1_754;
let cse_221 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT cse_214;
let cse_222 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM cse_207;
let cse_223 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM cse_214;
let cse_224 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_207;
let cse_225 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_214;
let cse_226 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul cse_214;
let cse_227 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 132460) ec51394_2794_1_167 cse_205;
let cse_228 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 3938572) ec51394_2794_1_148 cse_200;
let cse_229 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 132460) ec51394_2794_1_167 cse_205;
let cse_230 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40004) ec51394_2794_1_90 cse_192;
let cse_231 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 5069068) ec51394_2794_1_194 cse_203;
let cse_232 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40004) ec51394_2794_1_90 cse_192;
let cse_233 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 5069068) ec51394_2794_1_194 cse_203;
let cse_234 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28323840) ec51394_2794_1_176 cse_12 cse_127;
let cse_235 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22671360) ec51394_2794_1_173 cse_12 cse_128;
let cse_236 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12503040) ec51394_2794_1_154 cse_12 cse_129;
let cse_237 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 747372) ec51394_2794_1_100 cse_56 cse_76;
let cse_238 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40004) ec51394_2794_1_90 cse_192;
let cse_239 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3938572) ec51394_2794_1_148 cse_200;
let cse_240 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 5069068) ec51394_2794_1_194 cse_203;
let cse_241 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 3938572) ec51394_2794_1_148 cse_200;
let cse_242 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484871680) ec51394_2794_1_78 cse_56 cse_77;
let cse_243 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec51394_2794_1_90 cse_192;
let cse_244 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 3938572) ec51394_2794_1_148 cse_200;
let cse_245 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5494428) ec51394_2794_1_102 cse_56 cse_82;
let cse_246 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 3938572) ec51394_2794_1_148 cse_200;
let cse_247 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2825684480) ec51394_2794_1_88 cse_56 cse_83;
let cse_248 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 5069068) ec51394_2794_1_194 cse_203;
let cse_249 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 132460) ec51394_2794_1_167 cse_205;
let cse_250 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 132460) ec51394_2794_1_167 cse_205;
let cse_251 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3549201920) ec51394_2794_1_92 cse_56 cse_84;
let cse_252 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4363932) ec51394_2794_1_74 cse_56 cse_81;
let cse_253 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 132460) ec51394_2794_1_167 cse_205;
let cse_254 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5069068) ec51394_2794_1_194 cse_203;
let cse_255 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM cse_229;
let cse_256 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM cse_239;
let cse_257 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM cse_254;
let cse_258 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP cse_254;
let cse_259 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP cse_229;
let cse_260 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP cse_239;
let cse_261 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2251799813687748) ec51394_2794_1_70 cse_15 ec51394_2794_1_22 cse_3 ec51394_2794_1_421 cse_55;
let cse_262 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 8796093024708) ec51394_2794_1_81 cse_20 ec51394_2794_1_23 cse_3 ec51394_2794_1_374 cse_48;
let cse_263 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22671360) ec51394_2794_1_262 cse_235;
let cse_264 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 747372) ec51394_2794_1_169 cse_237;
let cse_265 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4363932) ec51394_2794_1_174 cse_252;
let cse_266 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 28323840) ec51394_2794_1_305 cse_234;
let cse_267 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 5494428) ec51394_2794_1_162 cse_245;
let cse_268 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 747372) ec51394_2794_1_169 cse_237;
let cse_269 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12503040) ec51394_2794_1_300 cse_236;
let cse_270 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12503040) ec51394_2794_1_300 cse_236;
let cse_271 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 22671360) ec51394_2794_1_262 cse_235;
let cse_272 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4363932) ec51394_2794_1_174 cse_252;
let cse_273 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12503040) ec51394_2794_1_300 cse_236;
let cse_274 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 28323840) ec51394_2794_1_305 cse_234;
let cse_275 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 28323840) ec51394_2794_1_305 cse_234;
let cse_276 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4363932) ec51394_2794_1_174 cse_252;
let cse_277 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5494428) ec51394_2794_1_162 cse_245;
let cse_278 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4363932) ec51394_2794_1_174 cse_252;
let cse_279 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 5494428) ec51394_2794_1_162 cse_245;
let cse_280 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 747372) ec51394_2794_1_169 cse_237;
let cse_281 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12503040) ec51394_2794_1_300 cse_236;
let cse_282 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 22671360) ec51394_2794_1_262 cse_235;
let cse_283 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 22671360) ec51394_2794_1_262 cse_235;
let cse_284 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 22671360) ec51394_2794_1_262 cse_235;
let cse_285 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 5494428) ec51394_2794_1_162 cse_245;
let cse_286 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 5494428) ec51394_2794_1_162 cse_245;
let cse_287 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28323840) ec51394_2794_1_305 cse_234;
let cse_288 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 747372) ec51394_2794_1_169 cse_237;
let cse_289 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 28323840) ec51394_2794_1_305 cse_234;
let cse_290 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4363932) ec51394_2794_1_174 cse_252;
let cse_291 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 747372) ec51394_2794_1_169 cse_237;
let cse_292 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12503040) ec51394_2794_1_300 cse_236;
let cse_293 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3549201920) ec51394_2794_1_196 ec51394_2794_1_62 cse_251;
let cse_294 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT cse_268;
let cse_295 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP cse_263;
let cse_296 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP cse_277;
let cse_297 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP cse_270;
let cse_298 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM cse_277;
let cse_299 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_270;
let cse_300 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM cse_263;
let cse_301 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP cse_272;
let cse_302 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP cse_287;
let cse_303 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT cse_277;
let cse_304 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul cse_263;
let cse_305 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT cse_263;
let cse_306 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul cse_270;
let cse_307 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_287;
let cse_308 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul cse_287;
let cse_309 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM cse_287;
let cse_310 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2825684480) ec51394_2794_1_182 ec51394_2794_1_62 cse_247;
let cse_311 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM cse_268;
let cse_312 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_263;
let cse_313 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM cse_270;
let cse_314 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT cse_272;
let cse_315 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT cse_270;
let cse_316 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM cse_272;
let cse_317 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT cse_287;
let cse_318 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484871680) ec51394_2794_1_189 ec51394_2794_1_62 cse_242;
let cse_319 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP cse_268;
let cse_320 := cse_295 ec51394_2794_1_139 ec51394_2794_1_390;
let cse_321 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4904172) ec51394_2794_1_737 cse_25 cse_144;
let cse_322 := cse_302 ec51394_2794_1_139 ec51394_2794_1_469;
let cse_323 := cse_297 ec51394_2794_1_139 ec51394_2794_1_468;
let cse_324 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2825684480) ec51394_2794_1_309 cse_310;
let cse_325 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2825684480) ec51394_2794_1_309 cse_310;
let cse_326 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 484871680) ec51394_2794_1_331 cse_318;
let cse_327 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 3549201920) ec51394_2794_1_264 cse_293;
let cse_328 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 484871680) ec51394_2794_1_331 cse_318;
let cse_329 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 3549201920) ec51394_2794_1_264 cse_293;
let cse_330 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2825684480) ec51394_2794_1_309 cse_310;
let cse_331 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 484871680) ec51394_2794_1_331 cse_318;
let cse_332 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2825684480) ec51394_2794_1_309 cse_310;
let cse_333 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 3549201920) ec51394_2794_1_264 cse_293;
let cse_334 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 484871680) ec51394_2794_1_331 cse_318;
let cse_335 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3549201920) ec51394_2794_1_264 cse_293;
let cse_336 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 3549201920) ec51394_2794_1_264 cse_293;
let cse_337 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2825684480) ec51394_2794_1_309 cse_310;
let cse_338 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 484871680) ec51394_2794_1_331 cse_318;
let cse_339 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_335;
let cse_340 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_324;
let cse_341 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul cse_331;
let cse_342 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP cse_331;
let cse_343 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP cse_335;
let cse_344 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul cse_324;
let cse_345 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT cse_331;
let cse_346 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP cse_324;
let cse_347 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM cse_324;
let cse_348 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM cse_335;
let cse_349 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_331;
let cse_350 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT cse_324;
let cse_351 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul cse_335;
let cse_352 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM cse_331;
let cse_353 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT cse_335;
let cse_354 := cse_343 ec51394_2794_1_139 ec51394_2794_1_404;
let cse_355 := cse_346 ec51394_2794_1_139 ec51394_2794_1_445;
let cse_356 := cse_342 ec51394_2794_1_139 ec51394_2794_1_491;
let cse_357 := cse_98 ec51394_2794_1_156 cse_18 ec51394_2794_1_1029 cse_103;
let cse_358 := cse_109 ec51394_2794_1_158 cse_18 ec51394_2794_1_1033 cse_99;
let cse_359 := cse_93 ec51394_2794_1_170 cse_18 ec51394_2794_1_1031 cse_101;
let cse_360 := cse_90 ec51394_2794_1_98 ec51394_2794_1_942 cse_42 cse_87;
let cse_361 := cse_47 (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2251799813687748)) cse_261;
let cse_362 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4904172) ec51394_2794_1_772 cse_18 cse_321;
let cse_363 := cse_50 (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8796093024708)) cse_262;
let cse_364 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4904172) ec51394_2794_1_786 ec51394_2794_1_942 cse_362;
let cse_365 := cse_141 ec51394_2794_1_113 cse_3 cse_34 cse_142;
let cse_366 := cse_140 ec51394_2794_1_109 cse_3 cse_37 cse_148;
let cse_367 := cse_152 ec51394_2794_1_72 cse_3 cse_38 cse_143;
let cse_368 := (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false cse_13 cse_5 Bool.false (nat_lit 1) (nat_lit 10) cse_130 (@Eq.refl Bool Bool.true)).1 cse_137;
let cse_369 := cse_98 ec51394_2794_1_104 ec51394_2794_1_769 ec51394_2794_1_791 cse_357;
let cse_370 := cse_93 ec51394_2794_1_94 ec51394_2794_1_769 ec51394_2794_1_790 cse_359;
let cse_371 := cse_109 ec51394_2794_1_83 ec51394_2794_1_769 ec51394_2794_1_792 cse_358;
let cse_372 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 20004) ec51394_2794_1_103 cse_134 ec51394_2794_1_19 cse_3 cse_45 cse_163;
let cse_373 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4904172) ec51394_2794_1_799 cse_22 cse_364;
let cse_374 := cse_187 ec51394_2794_1_53 cse_5 cse_64 cse_185;
let cse_375 := cse_180 ec51394_2794_1_68 cse_12 cse_35 cse_176;
let cse_376 := cse_186 ec51394_2794_1_111 cse_12 cse_40 cse_184;
let cse_377 := cse_174 ec51394_2794_1_115 cse_12 cse_32 cse_178;
let cse_378 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 44) ec51394_2794_1_93 cse_154 ec51394_2794_1_53 cse_5 cse_64 cse_185;
let cse_379 := cse_90 ec51394_2794_1_33 ec51394_2794_1_139 cse_26 cse_360;
let cse_380 := cse_206 ec51394_2794_1_179 ec51394_2794_1_769 cse_136 cse_212;
let cse_381 := cse_211 ec51394_2794_1_184 ec51394_2794_1_769 cse_135 cse_215;
let cse_382 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4904172) ec51394_2794_1_824 cse_56 cse_373;
let cse_383 := cse_93 ec51394_2794_1_9 ec51394_2794_1_225 ec51394_2794_1_380 cse_370;
let cse_384 := cse_98 ec51394_2794_1_30 ec51394_2794_1_225 ec51394_2794_1_463 cse_369;
let cse_385 := cse_109 ec51394_2794_1_43 ec51394_2794_1_225 ec51394_2794_1_451 cse_371;
let cse_386 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40004) ec51394_2794_1_90 cse_192 ec51394_2794_1_24 cse_14 cse_88 cse_238;
let cse_387 := cse_244 ec51394_2794_1_71 cse_18 cse_79 cse_241;
let cse_388 := cse_231 ec51394_2794_1_87 cse_18 cse_73 cse_233;
let cse_389 := cse_250 ec51394_2794_1_96 cse_18 cse_74 cse_253;
let cse_390 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4904172) ec51394_2794_1_849 ec51394_2794_1_62 cse_382;
let cse_391 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4904172) ec51394_2794_1_866 ec51394_2794_1_59 cse_390;
let cse_392 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4904172) ec51394_2794_1_902 ec51394_2794_1_60 cse_391;
let cse_393 := cse_282 ec51394_2794_1_173 cse_12 cse_128 cse_283;
let cse_394 := cse_281 ec51394_2794_1_154 cse_12 cse_129 cse_273;
let cse_395 := cse_265 ec51394_2794_1_74 cse_56 cse_81 cse_290;
let cse_396 := cse_285 ec51394_2794_1_102 cse_56 cse_82 cse_279;
let cse_397 := cse_275 ec51394_2794_1_176 cse_12 cse_127 cse_289;
let cse_398 := cse_264 ec51394_2794_1_100 cse_56 cse_76 cse_280;
let cse_399 := cse_140 ec51394_2794_1_50 cse_6 ec51394_2794_1_428 cse_366;
let cse_400 := cse_141 ec51394_2794_1_26 cse_6 ec51394_2794_1_478 cse_365;
let cse_401 := cse_139 ec51394_2794_1_26 cse_6 ec51394_2794_1_478 cse_365;
let cse_402 := cse_152 ec51394_2794_1_39 cse_6 ec51394_2794_1_388 cse_367;
let cse_403 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4904172) ec51394_2794_1_919 cse_392;
let cse_404 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4904172) ec51394_2794_1_919 cse_392;
let cse_405 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4904172) ec51394_2794_1_919 cse_392;
let cse_406 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4904172) ec51394_2794_1_919 cse_392;
let cse_407 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4904172) ec51394_2794_1_919 cse_392;
let cse_408 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq cse_403;
let cse_409 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev cse_403;
let cse_410 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_403;
let cse_411 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP cse_403;
let cse_412 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT cse_403;
let cse_413 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM cse_403;
let cse_414 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP cse_403;
let cse_415 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM cse_403;
let cse_416 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE cse_403;
let cse_417 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul cse_403;
let cse_418 := cse_414 ec51394_2794_1_61 ec51394_2794_1_1013;
let cse_419 := cse_414 ec51394_2794_1_65 ec51394_2794_1_946;
let cse_420 := cse_414 ec51394_2794_1_769 ec51394_2794_1_979;
let cse_421 := cse_100 (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 93145720)) cse_383;
let cse_422 := cse_111 (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3147320)) cse_384;
let cse_423 := cse_104 (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 116738680)) cse_385;
let cse_424 := cse_327 ec51394_2794_1_196 ec51394_2794_1_62 cse_251 cse_333;
let cse_425 := cse_325 ec51394_2794_1_182 ec51394_2794_1_62 cse_247 cse_337;
let cse_426 := cse_334 ec51394_2794_1_189 ec51394_2794_1_62 cse_242 cse_338;
let cse_427 := cse_174 ec51394_2794_1_21 cse_7 ec51394_2794_1_459 cse_377;
let cse_428 := cse_186 ec51394_2794_1_36 cse_7 ec51394_2794_1_394 cse_376;
let cse_429 := cse_180 ec51394_2794_1_8 cse_7 ec51394_2794_1_496 cse_375;
let cse_430 := cse_182 (nat_lit 1) cse_13 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) cse_378;
let cse_431 := cse_211 ec51394_2794_1_95 ec51394_2794_1_225 cse_107 cse_381;
let cse_432 := cse_206 ec51394_2794_1_85 ec51394_2794_1_225 cse_92 cse_380;
let cse_433 := cse_244 ec51394_2794_1_45 cse_25 ec51394_2794_1_411 cse_387;
let cse_434 := cse_250 ec51394_2794_1_57 cse_25 ec51394_2794_1_385 cse_389;
let cse_435 := cse_231 ec51394_2794_1_2 cse_25 ec51394_2794_1_402 cse_388;
let cse_436 := cse_285 ec51394_2794_1_56 cse_22 ec51394_2794_1_476 cse_396;
let cse_437 := cse_265 ec51394_2794_1_20 cse_22 ec51394_2794_1_475 cse_395;
let cse_438 := cse_264 ec51394_2794_1_14 cse_22 ec51394_2794_1_461 cse_398;
let cse_439 := cse_281 ec51394_2794_1_84 ec51394_2794_1_60 cse_72 cse_394;
let cse_440 := cse_275 ec51394_2794_1_82 ec51394_2794_1_60 cse_71 cse_397;
let cse_441 := cse_282 ec51394_2794_1_101 ec51394_2794_1_60 cse_70 cse_393;
let cse_442 := cse_211 ec51394_2794_1_38 ec51394_2794_1_139 cse_51 cse_431;
let cse_443 := cse_206 ec51394_2794_1_0 ec51394_2794_1_139 cse_54 cse_432;
let cse_444 := cse_327 ec51394_2794_1_92 cse_56 cse_84 cse_424;
let cse_445 := cse_334 ec51394_2794_1_78 cse_56 cse_77 cse_426;
let cse_446 := cse_325 ec51394_2794_1_88 cse_56 cse_83 cse_425;
let cse_447 := cse_275 ec51394_2794_1_49 cse_22 ec51394_2794_1_438 cse_440;
let cse_448 := cse_281 ec51394_2794_1_6 cse_22 ec51394_2794_1_389 cse_439;
let cse_449 := cse_282 ec51394_2794_1_15 cse_22 ec51394_2794_1_502 cse_441;
let cse_450 := cse_334 ec51394_2794_1_13 cse_25 ec51394_2794_1_460 cse_445;
let cse_451 := cse_325 ec51394_2794_1_5 cse_25 ec51394_2794_1_448 cse_446;
let cse_452 := cse_327 ec51394_2794_1_35 cse_25 ec51394_2794_1_457 cse_444;
let cse_453 := cse_271 (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 22671360)) cse_449;
let cse_454 := cse_292 (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12503040)) cse_448;
let cse_455 := cse_266 (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28323840)) cse_447;
let cse_456 := cse_326 (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 484871680)) cse_450;
let cse_457 := cse_332 (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2825684480)) cse_451;
let cse_458 := cse_329 (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3549201920)) cse_452;
let cse_459 := cse_407 ec51394_2794_1_902 ec51394_2794_1_60 cse_391 cse_405;
let cse_460 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev cse_177 cse_5 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) cse_13) ec51394_2794_1_341 ec51394_2794_1_272 (cse_182 ec51394_2794_1_53 cse_5 cse_64 cse_185) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP cse_177 cse_13 ec51394_2794_1_177 (nat_lit 10) (cse_187 (nat_lit 1) cse_13 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) cse_378)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear cse_13 cse_5 Bool.false (nat_lit 1) (nat_lit 9) cse_130);
let cse_461 := cse_407 ec51394_2794_1_866 ec51394_2794_1_59 cse_390 cse_459;
let cse_462 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 20004) ec51394_2794_1_103 cse_134 (Nat.add ec51394_2794_1_632 ec51394_2794_1_744) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_6 (nat_lit 0) (ec51394_2794_1_135 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP cse_158) (cse_167 (nat_lit 1) cse_6 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20004)) cse_372) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_158 ec51394_2794_1_632 ec51394_2794_1_744 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul cse_158 ec51394_2794_1_470 Bool.true (nat_lit 4999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT cse_158 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_3 (nat_lit 0) ec51394_2794_1_323 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM cse_158) (cse_165 ec51394_2794_1_19 cse_3 cse_45 cse_163) cse_24)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev cse_158 cse_8 cse_6 ec51394_2794_1_431 ec51394_2794_1_178 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM cse_158 cse_3 ec51394_2794_1_293 (nat_lit 5000) (cse_167 ec51394_2794_1_19 cse_3 cse_45 cse_163)) (cse_165 (nat_lit 1) cse_6 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20004)) cse_372) cse_31));
let cse_463 := cse_407 ec51394_2794_1_849 ec51394_2794_1_62 cse_382 cse_461;
let cse_464 := cse_407 ec51394_2794_1_824 cse_56 cse_373 cse_463;
let cse_465 := cse_407 ec51394_2794_1_799 cse_22 cse_364 cse_464;
let cse_466 := cse_407 ec51394_2794_1_786 ec51394_2794_1_942 cse_362 cse_465;
let cse_467 := cse_407 ec51394_2794_1_772 cse_18 cse_321 cse_466;
let cse_468 := cse_407 ec51394_2794_1_737 cse_25 cse_144 cse_467;
let cse_469 := cse_407 ec51394_2794_1_710 cse_7 cse_52 cse_468;
let cse_470 := cse_404 ec51394_2794_1_710 cse_7 cse_52 cse_468;
let cse_471 := cse_407 ec51394_2794_1_674 cse_12 ec51394_2794_1_1171 cse_469;
let cse_472 := cse_407 ec51394_2794_1_572 ec51394_2794_1_61 ec51394_2794_1_1159 cse_471;
let cse_473 := cse_404 ec51394_2794_1_572 ec51394_2794_1_61 ec51394_2794_1_1159 cse_471;
let cse_474 := cse_407 ec51394_2794_1_386 ec51394_2794_1_58 ec51394_2794_1_1139 cse_472;
let cse_475 := cse_407 ec51394_2794_1_343 ec51394_2794_1_66 ec51394_2794_1_1117 cse_474;
let cse_476 := cse_404 ec51394_2794_1_152 ec51394_2794_1_769 ec51394_2794_1_885 cse_475;
let cse_477 := cse_406 ec51394_2794_1_152 ec51394_2794_1_769 ec51394_2794_1_885 cse_475;
let cse_478 := cse_407 ec51394_2794_1_152 ec51394_2794_1_769 ec51394_2794_1_885 cse_475;
let cse_479 := cse_407 ec51394_2794_1_69 ec51394_2794_1_64 ec51394_2794_1_763 cse_478;
let cse_480 := cse_407 ec51394_2794_1_11 ec51394_2794_1_65 ec51394_2794_1_429 cse_479;
let cse_481 := cse_404 ec51394_2794_1_11 ec51394_2794_1_65 ec51394_2794_1_429 cse_479;
@Classical.byContradiction (@LE.le Real Real.instLE cse_28 cse_97) fun (h : Not (@LE.le Real Real.instLE cse_28 cse_97)) ↦
  let cse_0 := OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe cse_28 cse_97 h;
  let cse_1_1 := OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false cse_13 cse_28 cse_0 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 44) ec51394_2794_1_93 cse_154 ec51394_2794_1_868 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_13 (nat_lit 0) ec51394_2794_1_188 cse_194 cse_430 (nat_lit 9) (@Eq.refl Bool Bool.true) (cse_220 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT cse_177 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_5 (nat_lit 0) ec51394_2794_1_259 cse_199 cse_374 cse_137) cse_460));
  let cse_2 := (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false cse_28 cse_14 Bool.false (nat_lit 10000) (nat_lit 1) cse_91 (@Eq.refl Bool Bool.true)).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40004) ec51394_2794_1_90 cse_192 (Nat.add ec51394_2794_1_324 ec51394_2794_1_750) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_14 (nat_lit 0) (ec51394_2794_1_133 ec51394_2794_1_24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP cse_243) (cse_232 ec51394_2794_1_24 cse_14 cse_88 cse_238) (nat_lit 9999) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_243 ec51394_2794_1_324 ec51394_2794_1_750 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT cse_243 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_28 (nat_lit 0) ec51394_2794_1_193 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM cse_243) (cse_230 (nat_lit 1) cse_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) cse_386) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_13 cse_28 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 44) ec51394_2794_1_93 cse_154 ec51394_2794_1_868 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_13 (nat_lit 0) ec51394_2794_1_188 cse_194 cse_430 (nat_lit 9) (@Eq.refl Bool Bool.true) Bool.false (cse_220 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE cse_177 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_5 (nat_lit 0) ec51394_2794_1_259 cse_199 cse_374 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules cse_1 ec51394_2794_1_76 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 2))).1) cse_460)) cse_0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq cse_243 cse_28 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) cse_14) ec51394_2794_1_153 ec51394_2794_1_396 (cse_232 (nat_lit 1) cse_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) cse_386) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP cse_243 cse_14 ec51394_2794_1_266 (nat_lit 10000) (cse_230 ec51394_2794_1_24 cse_14 cse_88 cse_238)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear cse_28 cse_14 Bool.false (nat_lit 10000) (nat_lit 0) cse_91))));
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 4904172) ec51394_2794_1_919 cse_392 (Nat.add ec51394_2794_1_1237 ec51394_2794_1_1239) (cse_410 ec51394_2794_1_1237 ec51394_2794_1_1239 Bool.true Bool.true (cse_410 ec51394_2794_1_1230 ec51394_2794_1_1235 Bool.true Bool.false (cse_410 ec51394_2794_1_1187 ec51394_2794_1_1210 Bool.true Bool.true (cse_410 ec51394_2794_1_1164 ec51394_2794_1_978 Bool.false Bool.true (cse_417 ec51394_2794_1_1161 Bool.false (nat_lit 549) (cse_416 ec51394_2794_1_774 ec51394_2794_1_127 ec51394_2794_1_993 ec51394_2794_1_1026 (cse_415 ec51394_2794_1_769 ec51394_2794_1_980 (nat_lit 594) cse_477) (cse_418 (nat_lit 256) cse_473) ec51394_2794_1_514)) (cse_417 ec51394_2794_1_947 Bool.true (nat_lit 92942) (cse_412 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_2794_1_139 (nat_lit 0) ec51394_2794_1_940 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM cse_403) (cse_404 (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4904172)) cse_480) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (cse_410 ec51394_2794_1_1153 ec51394_2794_1_1170 Bool.true Bool.false (cse_417 ec51394_2794_1_1146 Bool.true (nat_lit 1346) (cse_412 ec51394_2794_1_231 ec51394_2794_1_784 ec51394_2794_1_948 ec51394_2794_1_989 (cse_415 ec51394_2794_1_139 ec51394_2794_1_939 (nat_lit 69) (cse_406 (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4904172)) cse_480))
    (cse_420 (nat_lit 100) cse_476) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (cse_417 ec51394_2794_1_1166 Bool.false (nat_lit 12799) (cse_409 cse_17 cse_12 ec51394_2794_1_1049 ec51394_2794_1_1028 (cse_415 cse_7 ec51394_2794_1_1037 (nat_lit 4) (cse_406 ec51394_2794_1_710 cse_7 cse_52 cse_468)) (cse_404 ec51394_2794_1_674 cse_12 ec51394_2794_1_1171 cse_469) cse_41)))) (cse_410 ec51394_2794_1_1218 ec51394_2794_1_1233 Bool.false Bool.false (cse_410 ec51394_2794_1_1176 ec51394_2794_1_1184 Bool.false Bool.false (cse_417 ec51394_2794_1_1173 Bool.false (nat_lit 12799) (cse_408 cse_25 cse_36 ec51394_2794_1_1046 ec51394_2794_1_1114 (cse_406 ec51394_2794_1_737 cse_25 cse_144 cse_467) (cse_414 cse_18 ec51394_2794_1_1086 (nat_lit 2) (cse_404 ec51394_2794_1_772 cse_18 cse_321 cse_466)) cse_69)) (cse_417 ec51394_2794_1_1182 Bool.false (nat_lit 25599) (cse_409 ec51394_2794_1_59 ec51394_2794_1_942 ec51394_2794_1_1125 ec51394_2794_1_1113 (cse_406 ec51394_2794_1_866 ec51394_2794_1_59 cse_390 cse_459) (cse_404 ec51394_2794_1_786 ec51394_2794_1_942 cse_362 cse_465) ec51394_2794_1_1128))) (cse_410 ec51394_2794_1_1189 ec51394_2794_1_1221 Bool.false Bool.false (cse_417 ec51394_2794_1_1188 Bool.false (nat_lit 12799) (cse_408 ec51394_2794_1_62 ec51394_2794_1_397 ec51394_2794_1_1121 ec51394_2794_1_1141 (cse_406 ec51394_2794_1_849 ec51394_2794_1_62 cse_382 cse_461) (cse_411 ec51394_2794_1_143 ec51394_2794_1_64 ec51394_2794_1_976 ec51394_2794_1_972 (cse_419 (nat_lit 4) cse_481) (cse_404 ec51394_2794_1_69 ec51394_2794_1_64 ec51394_2794_1_763 cse_478)) ec51394_2794_1_508))
    (cse_410 ec51394_2794_1_1195 ec51394_2794_1_1177 Bool.false Bool.false (cse_417 ec51394_2794_1_1193 Bool.false (nat_lit 25599) (cse_409 ec51394_2794_1_439 ec51394_2794_1_59 ec51394_2794_1_1152 ec51394_2794_1_1124 (cse_413 ec51394_2794_1_140 ec51394_2794_1_66 ec51394_2794_1_970 ec51394_2794_1_992 (cse_415 ec51394_2794_1_65 ec51394_2794_1_949 (nat_lit 8) (cse_406 ec51394_2794_1_11 ec51394_2794_1_65 ec51394_2794_1_429 cse_479)) (cse_406 ec51394_2794_1_343 ec51394_2794_1_66 ec51394_2794_1_1117 cse_474)) (cse_404 ec51394_2794_1_866 ec51394_2794_1_59 cse_390 cse_459) ec51394_2794_1_511)) (cse_417 ec51394_2794_1_1175 Bool.false (nat_lit 12799) (cse_409 ec51394_2794_1_91 ec51394_2794_1_60 ec51394_2794_1_995 ec51394_2794_1_1126 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM cse_403 ec51394_2794_1_58 ec51394_2794_1_995 (cse_404 ec51394_2794_1_386 ec51394_2794_1_58 ec51394_2794_1_1139 cse_472)) (cse_404 ec51394_2794_1_902 ec51394_2794_1_60 cse_391 cse_405) ec51394_2794_1_4)))))) (cse_410 ec51394_2794_1_1232 ec51394_2794_1_1236 Bool.false Bool.true (cse_410 ec51394_2794_1_1206 ec51394_2794_1_1217 Bool.false Bool.false (cse_410 ec51394_2794_1_1149 ec51394_2794_1_1160 Bool.false Bool.false (cse_417 ec51394_2794_1_1140 Bool.false (nat_lit 140799) (cse_409 ec51394_2794_1_769 ec51394_2794_1_65 ec51394_2794_1_980 ec51394_2794_1_946 cse_477 cse_481 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))) (cse_417 ec51394_2794_1_1158 Bool.false (nat_lit 12799) (cse_408 ec51394_2794_1_64 ec51394_2794_1_124 ec51394_2794_1_975 ec51394_2794_1_1025
    (cse_406 ec51394_2794_1_69 ec51394_2794_1_64 ec51394_2794_1_763 cse_478) (cse_418 (nat_lit 4) cse_473) ec51394_2794_1_228))) (cse_410 ec51394_2794_1_1165 ec51394_2794_1_1186 Bool.false Bool.false (cse_417 ec51394_2794_1_1162 Bool.false (nat_lit 25599) (cse_409 ec51394_2794_1_129 ec51394_2794_1_66 ec51394_2794_1_1024 ec51394_2794_1_994 (cse_415 ec51394_2794_1_61 ec51394_2794_1_1011 (nat_lit 8) (cse_406 ec51394_2794_1_572 ec51394_2794_1_61 ec51394_2794_1_1159 cse_471)) (cse_404 ec51394_2794_1_343 ec51394_2794_1_66 ec51394_2794_1_1117 cse_474) ec51394_2794_1_219)) (cse_417 ec51394_2794_1_1185 Bool.false (nat_lit 12799) (cse_408 ec51394_2794_1_58 ec51394_2794_1_377 ec51394_2794_1_996 ec51394_2794_1_1157 (cse_406 ec51394_2794_1_386 ec51394_2794_1_58 ec51394_2794_1_1139 cse_472) (cse_411 ec51394_2794_1_119 ec51394_2794_1_61 ec51394_2794_1_973 ec51394_2794_1_1013 (cse_419 (nat_lit 1) cse_481) cse_473) ec51394_2794_1_505)))) (cse_410 ec51394_2794_1_1223 ec51394_2794_1_1234 Bool.false Bool.true (cse_410 ec51394_2794_1_1174 ec51394_2794_1_1208 Bool.false Bool.false (cse_417 ec51394_2794_1_1172 Bool.false (nat_lit 25599) (cse_416 ec51394_2794_1_942 cse_7 ec51394_2794_1_1109 ec51394_2794_1_1040 (cse_406 ec51394_2794_1_786 ec51394_2794_1_942 cse_362 cse_465) cse_470 cse_23)) (cse_417 ec51394_2794_1_1205 Bool.false (nat_lit 12799) (cse_409 cse_21 cse_22 ec51394_2794_1_1178 ec51394_2794_1_1118 (cse_413 cse_12 ec51394_2794_1_60 ec51394_2794_1_1027 ec51394_2794_1_1127 (cse_406 ec51394_2794_1_674 cse_12 ec51394_2794_1_1171 cse_469)
    (cse_406 ec51394_2794_1_902 ec51394_2794_1_60 cse_391 cse_405)) (cse_404 ec51394_2794_1_799 cse_22 cse_364 cse_464) cse_368))) (cse_410 ec51394_2794_1_1209 ec51394_2794_1_1222 Bool.false Bool.true (cse_417 ec51394_2794_1_1207 Bool.false (nat_lit 12799) (cse_408 cse_56 cse_49 ec51394_2794_1_1120 ec51394_2794_1_1179 (cse_406 ec51394_2794_1_824 cse_56 cse_373 cse_463) (cse_411 cse_25 ec51394_2794_1_62 ec51394_2794_1_1045 ec51394_2794_1_1122 (cse_404 ec51394_2794_1_737 cse_25 cse_144 cse_467) (cse_404 ec51394_2794_1_849 ec51394_2794_1_62 cse_382 cse_461)) cse_2)) (cse_410 ec51394_2794_1_1183 ec51394_2794_1_1196 Bool.true Bool.false (cse_417 ec51394_2794_1_1181 Bool.true (nat_lit 12799) (cse_412 cse_22 cse_56 ec51394_2794_1_1116 ec51394_2794_1_1119 (cse_406 ec51394_2794_1_799 cse_22 cse_364 cse_464) (cse_404 ec51394_2794_1_824 cse_56 cse_373 cse_463) cse_1_1)) (cse_417 ec51394_2794_1_1194 Bool.false (nat_lit 25599) (cse_416 cse_18 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_7 ec51394_2794_1_775) ec51394_2794_1_1082 ec51394_2794_1_1163 (cse_406 ec51394_2794_1_772 cse_18 cse_321 cse_466) (cse_411 cse_7 ec51394_2794_1_775 ec51394_2794_1_1040 ec51394_2794_1_988 cse_470 (cse_420 (nat_lit 13) cse_476)) (ec51394_2794_1_106 (nat_lit 13) cse_6 cse_3 cse_462 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 29441003541640464863232) ec51394_2794_1_180 cse_133 (Nat.add ec51394_2794_1_631 ec51394_2794_1_1089) cse_6 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale
    (nat_lit 8192) cse_3) ec51394_2794_1_400 (Nat.mul (nat_lit 8192) ec51394_2794_1_568) cse_401 (cse_164 cse_3 ec51394_2794_1_568 (nat_lit 8192) (cse_151 ec51394_2794_1_113 cse_3 cse_34 cse_142)) (nat_lit 624) (@Eq.refl Bool Bool.true) Bool.true (cse_166 ec51394_2794_1_631 ec51394_2794_1_1089 Bool.true Bool.true (cse_162 ec51394_2794_1_474 Bool.true (nat_lit 7360250885410111094783) (cse_168 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_2794_1_139 (nat_lit 0) ec51394_2794_1_326 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM cse_156) (cse_139 (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 29441003541640464863232)) cse_400) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (cse_166 ec51394_2794_1_857 ec51394_2794_1_813 Bool.false Bool.true (cse_162 ec51394_2794_1_817 Bool.false (nat_lit 1023) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq cse_156 cse_6 cse_8 ec51394_2794_1_437 ec51394_2794_1_651 (cse_151 ec51394_2794_1_26 cse_6 ec51394_2794_1_478 cse_365) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP cse_156 cse_3 ec51394_2794_1_628 (nat_lit 5000) (cse_139 ec51394_2794_1_113 cse_3 cse_34 cse_142)) cse_31)) (cse_162 ec51394_2794_1_782 Bool.true (nat_lit 398) (cse_168 ec51394_2794_1_199 cse_6 ec51394_2794_1_497 ec51394_2794_1_400 (cse_164 ec51394_2794_1_139 ec51394_2794_1_294 (nat_lit 18446744073709551616) (cse_151 (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil
    (nat_lit 29441003541640464863232)) cse_400)) cse_401 (cse_11 ec51394_2794_1_199 (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (cse_10 ec51394_2794_1_199) cse_18 ec51394_2794_1_893 (ec51394_2794_1_106 (nat_lit 64) cse_6 ec51394_2794_1_139 cse_462) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 116738680) ec51394_2794_1_285 cse_63 (Nat.add ec51394_2794_1_1038 ec51394_2794_1_1035) ec51394_2794_1_893 cse_18 (Nat.add ec51394_2794_1_542 ec51394_2794_1_713) (ec51394_2794_1_365 ec51394_2794_1_158) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP cse_110 ec51394_2794_1_225 ec51394_2794_1_789 ec51394_2794_1_542 ec51394_2794_1_713 (cse_104 ec51394_2794_1_43 ec51394_2794_1_225 ec51394_2794_1_451 cse_371) (cse_113 ec51394_2794_1_769 ec51394_2794_1_645 (nat_lit 64) (cse_104 ec51394_2794_1_83 ec51394_2794_1_769 ec51394_2794_1_792 cse_358))) (cse_108 ec51394_2794_1_158 cse_18 ec51394_2794_1_1033 cse_99) (nat_lit 255999) (@Eq.refl Bool Bool.true) (cse_119 ec51394_2794_1_1038 ec51394_2794_1_1035 Bool.true Bool.true (cse_119 ec51394_2794_1_734 ec51394_2794_1_915 Bool.false Bool.true (cse_116 ec51394_2794_1_665 Bool.false (nat_lit 255999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE cse_110 ec51394_2794_1_225 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_2794_1_591 (nat_lit 0) (cse_108 ec51394_2794_1_43 ec51394_2794_1_225 ec51394_2794_1_451 cse_371) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP cse_110) ec51394_2794_1_512)) (cse_116 ec51394_2794_1_883 Bool.true
    (nat_lit 1638399) (cse_121 ec51394_2794_1_778 ec51394_2794_1_212 ec51394_2794_1_726 ec51394_2794_1_581 (cse_125 ec51394_2794_1_769 ec51394_2794_1_647 (nat_lit 10) (cse_108 ec51394_2794_1_83 ec51394_2794_1_769 ec51394_2794_1_792 cse_358)) (cse_113 ec51394_2794_1_139 ec51394_2794_1_455 (nat_lit 7) cse_423) ec51394_2794_1_1238))) (cse_119 ec51394_2794_1_934 ec51394_2794_1_689 Bool.true Bool.true (cse_116 ec51394_2794_1_904 Bool.true (nat_lit 9) (cse_121 ec51394_2794_1_222 cse_39 ec51394_2794_1_630 ec51394_2794_1_756 (cse_125 ec51394_2794_1_139 ec51394_2794_1_405 (nat_lit 1228867) (cse_108 (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 116738680)) cse_385)) (cse_113 cse_18 ec51394_2794_1_733 (nat_lit 25600) (cse_104 ec51394_2794_1_158 cse_18 ec51394_2794_1_1033 cse_99)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 5069068) ec51394_2794_1_194 cse_203 (Nat.add ec51394_2794_1_797 ec51394_2794_1_851) ec51394_2794_1_222 cse_39 (Nat.mul (nat_lit 1228867) ec51394_2794_1_275) (Nat.mul (nat_lit 25600) ec51394_2794_1_615) (cse_258 ec51394_2794_1_139 ec51394_2794_1_275 (nat_lit 1228867) (cse_248 (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5069068)) cse_435)) (cse_257 cse_18 ec51394_2794_1_615 (nat_lit 25600) (cse_240 ec51394_2794_1_87 cse_18 cse_73 cse_233)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_254 ec51394_2794_1_797 ec51394_2794_1_851 Bool.true Bool.false
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT cse_254 ec51394_2794_1_222 cse_53 ec51394_2794_1_484 ec51394_2794_1_617 (cse_257 ec51394_2794_1_139 ec51394_2794_1_290 (nat_lit 1228867) (cse_240 (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5069068)) cse_435)) (cse_258 cse_25 ec51394_2794_1_488 (nat_lit 12800) (cse_248 ec51394_2794_1_2 cse_25 ec51394_2794_1_402 cse_388)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 3549201920) ec51394_2794_1_264 cse_293 (Nat.add ec51394_2794_1_935 ec51394_2794_1_1142) ec51394_2794_1_222 cse_53 (Nat.mul (nat_lit 1228867) ec51394_2794_1_404) (Nat.mul (nat_lit 12800) ec51394_2794_1_629) (cse_354 (nat_lit 1228867) cse_458) (cse_348 cse_25 ec51394_2794_1_629 (nat_lit 12800) (cse_336 ec51394_2794_1_35 cse_25 ec51394_2794_1_457 cse_444)) (nat_lit 639) (@Eq.refl Bool Bool.true) (cse_339 ec51394_2794_1_935 ec51394_2794_1_1142 Bool.true Bool.true (cse_351 ec51394_2794_1_897 Bool.true (nat_lit 12799) (cse_353 ec51394_2794_1_145 ec51394_2794_1_213 ec51394_2794_1_751 ec51394_2794_1_547 (cse_348 ec51394_2794_1_62 ec51394_2794_1_692 (nat_lit 640) (cse_336 ec51394_2794_1_196 ec51394_2794_1_62 cse_251 cse_333)) (cse_354 (nat_lit 5957) cse_458) ec51394_2794_1_1244)) (cse_339 ec51394_2794_1_909 ec51394_2794_1_1022 Bool.true Bool.false (cse_351 ec51394_2794_1_882 Bool.true (nat_lit 639) (cse_353 ec51394_2794_1_245 cse_78 ec51394_2794_1_566 ec51394_2794_1_701 (cse_348 ec51394_2794_1_139 ec51394_2794_1_424
    (nat_lit 1348007) (cse_336 (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3549201920)) cse_452)) (cse_343 cse_56 ec51394_2794_1_688 (nat_lit 12800) (cse_329 ec51394_2794_1_92 cse_56 cse_84 cse_424)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 5494428) ec51394_2794_1_162 cse_245 (Nat.add ec51394_2794_1_804 ec51394_2794_1_839) ec51394_2794_1_245 cse_78 (Nat.mul (nat_lit 1348007) ec51394_2794_1_332) (Nat.mul (nat_lit 12800) ec51394_2794_1_521) (cse_296 ec51394_2794_1_139 ec51394_2794_1_332 (nat_lit 1348007) (cse_267 (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5494428)) cse_436)) (cse_298 cse_56 ec51394_2794_1_521 (nat_lit 12800) (cse_286 ec51394_2794_1_102 cse_56 cse_82 cse_279)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_277 ec51394_2794_1_804 ec51394_2794_1_839 Bool.true Bool.true (cse_303 ec51394_2794_1_245 cse_46 ec51394_2794_1_433 ec51394_2794_1_545 (cse_298 ec51394_2794_1_139 ec51394_2794_1_269 (nat_lit 1348007) (cse_286 (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5494428)) cse_436)) (cse_296 cse_22 ec51394_2794_1_414 (nat_lit 12800) (cse_267 ec51394_2794_1_56 cse_22 ec51394_2794_1_476 cse_396)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 28323840) ec51394_2794_1_305 cse_234 (Nat.add ec51394_2794_1_936 ec51394_2794_1_1143) ec51394_2794_1_245 cse_46
    (Nat.mul (nat_lit 1348007) ec51394_2794_1_469) (Nat.mul (nat_lit 12800) ec51394_2794_1_538) (cse_322 (nat_lit 1348007) cse_455) (cse_309 cse_22 ec51394_2794_1_538 (nat_lit 12800) (cse_274 ec51394_2794_1_49 cse_22 ec51394_2794_1_438 cse_440)) (nat_lit 4) (@Eq.refl Bool Bool.true) (cse_307 ec51394_2794_1_936 ec51394_2794_1_1143 Bool.true Bool.true (cse_308 ec51394_2794_1_898 Bool.true (nat_lit 2559) (cse_317 ec51394_2794_1_211 cse_29 ec51394_2794_1_576 ec51394_2794_1_749 (cse_309 ec51394_2794_1_139 ec51394_2794_1_413 (nat_lit 2691) (cse_274 (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28323840)) cse_447)) (cse_302 cse_12 ec51394_2794_1_732 (nat_lit 25) (cse_266 ec51394_2794_1_176 cse_12 cse_127 cse_289)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 45056) ec51394_2794_1_172 cse_138 (Nat.add ec51394_2794_1_834 ec51394_2794_1_856) ec51394_2794_1_211 cse_29 (Nat.mul (nat_lit 2691) ec51394_2794_1_313) (Nat.mul (nat_lit 25) ec51394_2794_1_527) (cse_195 ec51394_2794_1_139 ec51394_2794_1_313 (nat_lit 2691) (cse_175 (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 45056)) cse_428)) (cse_197 cse_12 ec51394_2794_1_527 (nat_lit 25) (cse_181 ec51394_2794_1_111 cse_12 cse_40 cse_184)) (nat_lit 3) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_172 ec51394_2794_1_834 ec51394_2794_1_856 Bool.true Bool.false (cse_202 ec51394_2794_1_796 Bool.true
    (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT cse_172 ec51394_2794_1_211 cse_16 ec51394_2794_1_395 ec51394_2794_1_623 (cse_197 ec51394_2794_1_139 ec51394_2794_1_281 (nat_lit 2691) (cse_181 (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 45056)) cse_428)) (cse_195 cse_7 ec51394_2794_1_432 (nat_lit 100) (cse_175 ec51394_2794_1_36 cse_7 ec51394_2794_1_394 cse_376)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 27164) ec51394_2794_1_344 cse_170 (Nat.add ec51394_2794_1_759 ec51394_2794_1_1155) ec51394_2794_1_211 cse_16 (Nat.mul (nat_lit 2691) ec51394_2794_1_579) (Nat.mul (nat_lit 100) ec51394_2794_1_381) (cse_219 ec51394_2794_1_139 ec51394_2794_1_579 (nat_lit 2691) (cse_210 ec51394_2794_1_38 ec51394_2794_1_139 cse_51 cse_431)) (cse_222 cse_7 ec51394_2794_1_381 (nat_lit 100) (cse_209 (nat_lit 1) cse_7 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 27164)) cse_442)) (nat_lit 0) (@Eq.refl Bool Bool.true) (cse_224 ec51394_2794_1_759 ec51394_2794_1_1155 Bool.false Bool.true (cse_216 ec51394_2794_1_717 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE cse_207 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_2794_1_225 (nat_lit 0) ec51394_2794_1_679 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM cse_207) (cse_210 ec51394_2794_1_95 ec51394_2794_1_225 cse_107 cse_381) ec51394_2794_1_506)) (cse_224 ec51394_2794_1_944 ec51394_2794_1_1020 Bool.true Bool.true
    (cse_216 ec51394_2794_1_921 Bool.true (nat_lit 38) (cse_218 ec51394_2794_1_231 ec51394_2794_1_784 ec51394_2794_1_673 ec51394_2794_1_741 (cse_222 ec51394_2794_1_139 ec51394_2794_1_567 (nat_lit 69) (cse_209 ec51394_2794_1_38 ec51394_2794_1_139 cse_51 cse_431)) (cse_219 ec51394_2794_1_769 ec51394_2794_1_703 (nat_lit 100) (cse_210 ec51394_2794_1_184 ec51394_2794_1_769 cse_135 cse_215)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (cse_216 ec51394_2794_1_998 Bool.true (nat_lit 99) (cse_218 (ec51394_2794_1_291 ec51394_2794_1_785) cse_7 ec51394_2794_1_923 ec51394_2794_1_450 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM cse_207 ec51394_2794_1_225 ec51394_2794_1_785 ec51394_2794_1_687 ec51394_2794_1_746 (cse_209 ec51394_2794_1_95 ec51394_2794_1_225 cse_107 cse_381) (cse_222 ec51394_2794_1_769 ec51394_2794_1_730 (nat_lit 39) (cse_209 ec51394_2794_1_184 ec51394_2794_1_769 cse_135 cse_215))) (cse_210 (nat_lit 1) cse_7 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 27164)) cse_442) (ec51394_2794_1_63 (nat_lit 39) (nat_lit 0) ec51394_2794_1_139 cse_3 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 2251799813687748) ec51394_2794_1_70 cse_15 (Nat.add ec51394_2794_1_771 ec51394_2794_1_507) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 549755813888) ec51394_2794_1_139) cse_3 (Nat.mul (nat_lit 549755813888) ec51394_2794_1_159) (ec51394_2794_1_121 ec51394_2794_1_22)
    (cse_67 ec51394_2794_1_139 ec51394_2794_1_159 (nat_lit 549755813888) cse_361) (cse_44 ec51394_2794_1_22 cse_3 ec51394_2794_1_421 cse_55) (nat_lit 624) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_57 ec51394_2794_1_771 ec51394_2794_1_507 Bool.true Bool.true (cse_61 ec51394_2794_1_217 cse_9 ec51394_2794_1_277 ec51394_2794_1_500 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM cse_57 ec51394_2794_1_139 ec51394_2794_1_187 (nat_lit 562949953421312) (cse_44 (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2251799813687748)) cse_261)) (cse_67 cse_3 ec51394_2794_1_325 (nat_lit 625) (cse_47 ec51394_2794_1_22 cse_3 ec51394_2794_1_421 cse_55)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 18014398509501988) ec51394_2794_1_151 cse_131 (Nat.add ec51394_2794_1_788 ec51394_2794_1_815) ec51394_2794_1_217 cse_9 (Nat.mul (nat_lit 562949953421312) ec51394_2794_1_283) (Nat.mul (nat_lit 625) ec51394_2794_1_610) (cse_161 ec51394_2794_1_139 ec51394_2794_1_283 (nat_lit 562949953421312) (cse_145 (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18014398509501988)) cse_402)) (cse_159 cse_3 ec51394_2794_1_610 (nat_lit 625) (cse_155 ec51394_2794_1_72 cse_3 cse_38 cse_143)) (nat_lit 7) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_146 ec51394_2794_1_788 ec51394_2794_1_815 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT cse_146 ec51394_2794_1_202 cse_6 ec51394_2794_1_427 ec51394_2794_1_449
    (cse_159 ec51394_2794_1_139 ec51394_2794_1_330 (nat_lit 4503599627370496) (cse_155 (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18014398509501988)) cse_402)) (cse_145 ec51394_2794_1_39 cse_6 ec51394_2794_1_388 cse_367) (cse_11 ec51394_2794_1_202 (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (cse_10 ec51394_2794_1_202) cse_18 ec51394_2794_1_889 (ec51394_2794_1_106 (nat_lit 52) cse_6 ec51394_2794_1_139 cse_462) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 93145720) ec51394_2794_1_314 cse_62 (Nat.add ec51394_2794_1_1041 ec51394_2794_1_1039) ec51394_2794_1_889 cse_18 (Nat.add ec51394_2794_1_544 ec51394_2794_1_694) (ec51394_2794_1_372 ec51394_2794_1_170) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP cse_106 ec51394_2794_1_225 ec51394_2794_1_776 ec51394_2794_1_544 ec51394_2794_1_694 (cse_100 ec51394_2794_1_9 ec51394_2794_1_225 ec51394_2794_1_380 cse_370) (cse_123 ec51394_2794_1_769 ec51394_2794_1_681 (nat_lit 52) (cse_100 ec51394_2794_1_94 ec51394_2794_1_769 ec51394_2794_1_790 cse_359))) (cse_105 ec51394_2794_1_170 cse_18 ec51394_2794_1_1031 cse_101) (nat_lit 255999) (@Eq.refl Bool Bool.true) (cse_124 ec51394_2794_1_1041 ec51394_2794_1_1039 Bool.true Bool.true (cse_124 ec51394_2794_1_735 ec51394_2794_1_914 Bool.false Bool.true (cse_122 ec51394_2794_1_649 Bool.false (nat_lit 255999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE cse_106 ec51394_2794_1_225 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_2794_1_518
    (nat_lit 0) (cse_105 ec51394_2794_1_9 ec51394_2794_1_225 ec51394_2794_1_380 cse_370) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP cse_106) ec51394_2794_1_512)) (cse_122 ec51394_2794_1_867 Bool.true (nat_lit 1331199) (cse_117 ec51394_2794_1_778 ec51394_2794_1_212 ec51394_2794_1_711 ec51394_2794_1_525 (cse_126 ec51394_2794_1_769 ec51394_2794_1_643 (nat_lit 10) (cse_105 ec51394_2794_1_94 ec51394_2794_1_769 ec51394_2794_1_790 cse_359)) (cse_123 ec51394_2794_1_139 ec51394_2794_1_480 (nat_lit 7) cse_421) ec51394_2794_1_1238))) (cse_124 ec51394_2794_1_930 ec51394_2794_1_691 Bool.true Bool.true (cse_122 ec51394_2794_1_906 Bool.true (nat_lit 9) (cse_117 ec51394_2794_1_254 cse_39 ec51394_2794_1_592 ec51394_2794_1_752 (cse_126 ec51394_2794_1_139 ec51394_2794_1_442 (nat_lit 946243) (cse_105 (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 93145720)) cse_383)) (cse_123 cse_18 ec51394_2794_1_693 (nat_lit 25600) (cse_100 ec51394_2794_1_170 cse_18 ec51394_2794_1_1031 cse_101)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 3938572) ec51394_2794_1_148 cse_200 (Nat.add ec51394_2794_1_800 ec51394_2794_1_859) ec51394_2794_1_254 cse_39 (Nat.mul (nat_lit 946243) ec51394_2794_1_295) (Nat.mul (nat_lit 25600) ec51394_2794_1_531) (cse_260 ec51394_2794_1_139 ec51394_2794_1_295 (nat_lit 946243) (cse_246 (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3938572)) cse_433)) (cse_256 cse_18 ec51394_2794_1_531
    (nat_lit 25600) (cse_228 ec51394_2794_1_71 cse_18 cse_79 cse_241)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_239 ec51394_2794_1_800 ec51394_2794_1_859 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT cse_239 ec51394_2794_1_254 cse_53 ec51394_2794_1_399 ec51394_2794_1_528 (cse_256 ec51394_2794_1_139 ec51394_2794_1_321 (nat_lit 946243) (cse_228 (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3938572)) cse_433)) (cse_260 cse_25 ec51394_2794_1_410 (nat_lit 12800) (cse_246 ec51394_2794_1_45 cse_25 ec51394_2794_1_411 cse_387)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 2825684480) ec51394_2794_1_309 cse_310 (Nat.add ec51394_2794_1_928 ec51394_2794_1_1147) ec51394_2794_1_254 cse_53 (Nat.mul (nat_lit 946243) ec51394_2794_1_445) (Nat.mul (nat_lit 12800) ec51394_2794_1_603) (cse_355 (nat_lit 946243) cse_457) (cse_347 cse_25 ec51394_2794_1_603 (nat_lit 12800) (cse_330 ec51394_2794_1_5 cse_25 ec51394_2794_1_448 cse_446)) (nat_lit 639) (@Eq.refl Bool Bool.true) (cse_340 ec51394_2794_1_928 ec51394_2794_1_1147 Bool.true Bool.true (cse_344 ec51394_2794_1_905 Bool.true (nat_lit 12799) (cse_350 ec51394_2794_1_145 ec51394_2794_1_213 ec51394_2794_1_753 ec51394_2794_1_611 (cse_347 ec51394_2794_1_62 ec51394_2794_1_709 (nat_lit 640) (cse_330 ec51394_2794_1_182 ec51394_2794_1_62 cse_247 cse_337)) (cse_355 (nat_lit 5957) cse_457) ec51394_2794_1_1244)) (cse_340 ec51394_2794_1_910 ec51394_2794_1_1021 Bool.true Bool.false
    (cse_344 ec51394_2794_1_862 Bool.true (nat_lit 639) (cse_350 ec51394_2794_1_216 cse_78 ec51394_2794_1_548 ec51394_2794_1_699 (cse_347 ec51394_2794_1_139 ec51394_2794_1_492 (nat_lit 1065383) (cse_330 (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2825684480)) cse_451)) (cse_346 cse_56 ec51394_2794_1_658 (nat_lit 12800) (cse_332 ec51394_2794_1_88 cse_56 cse_83 cse_425)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4363932) ec51394_2794_1_174 cse_252 (Nat.add ec51394_2794_1_810 ec51394_2794_1_836) ec51394_2794_1_216 cse_78 (Nat.mul (nat_lit 1065383) ec51394_2794_1_342) (Nat.mul (nat_lit 12800) ec51394_2794_1_571) (cse_301 ec51394_2794_1_139 ec51394_2794_1_342 (nat_lit 1065383) (cse_278 (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4363932)) cse_437)) (cse_316 cse_56 ec51394_2794_1_571 (nat_lit 12800) (cse_276 ec51394_2794_1_74 cse_56 cse_81 cse_290)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_272 ec51394_2794_1_810 ec51394_2794_1_836 Bool.true Bool.true (cse_314 ec51394_2794_1_216 cse_46 ec51394_2794_1_378 ec51394_2794_1_608 (cse_316 ec51394_2794_1_139 ec51394_2794_1_318 (nat_lit 1065383) (cse_276 (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4363932)) cse_437)) (cse_301 cse_22 ec51394_2794_1_420 (nat_lit 12800) (cse_278 ec51394_2794_1_20 cse_22 ec51394_2794_1_475 cse_395))
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 22671360) ec51394_2794_1_262 cse_235 (Nat.add ec51394_2794_1_931 ec51394_2794_1_1145) ec51394_2794_1_216 cse_46 (Nat.mul (nat_lit 1065383) ec51394_2794_1_390) (Nat.mul (nat_lit 12800) ec51394_2794_1_558) (cse_320 (nat_lit 1065383) cse_453) (cse_300 cse_22 ec51394_2794_1_558 (nat_lit 12800) (cse_284 ec51394_2794_1_15 cse_22 ec51394_2794_1_502 cse_441)) (nat_lit 4) (@Eq.refl Bool Bool.true) (cse_312 ec51394_2794_1_931 ec51394_2794_1_1145 Bool.true Bool.true (cse_304 ec51394_2794_1_895 Bool.true (nat_lit 2559) (cse_305 ec51394_2794_1_197 cse_29 ec51394_2794_1_532 ec51394_2794_1_742 (cse_300 ec51394_2794_1_139 ec51394_2794_1_446 (nat_lit 2139) (cse_284 (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 22671360)) cse_449)) (cse_295 cse_12 ec51394_2794_1_724 (nat_lit 25) (cse_271 ec51394_2794_1_173 cse_12 cse_128 cse_283)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 36224) ec51394_2794_1_171 cse_153 (Nat.add ec51394_2794_1_838 ec51394_2794_1_858) ec51394_2794_1_197 cse_29 (Nat.mul (nat_lit 2139) ec51394_2794_1_311) (Nat.mul (nat_lit 25) ec51394_2794_1_537) (cse_191 ec51394_2794_1_139 ec51394_2794_1_311 (nat_lit 2139) (cse_179 (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36224)) cse_429)) (cse_198 cse_12 ec51394_2794_1_537 (nat_lit 25) (cse_183 ec51394_2794_1_68 cse_12 cse_35 cse_176)) (nat_lit 3)
    (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_188 ec51394_2794_1_838 ec51394_2794_1_858 Bool.true Bool.false (cse_201 ec51394_2794_1_808 Bool.true (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT cse_188 ec51394_2794_1_197 cse_16 ec51394_2794_1_425 ec51394_2794_1_625 (cse_198 ec51394_2794_1_139 ec51394_2794_1_316 (nat_lit 2139) (cse_183 (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36224)) cse_429)) (cse_191 cse_7 ec51394_2794_1_393 (nat_lit 100) (cse_179 ec51394_2794_1_8 cse_7 ec51394_2794_1_496 cse_375)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 21756) ec51394_2794_1_268 cse_171 (Nat.add ec51394_2794_1_758 ec51394_2794_1_1154) ec51394_2794_1_197 cse_16 (Nat.mul (nat_lit 2139) ec51394_2794_1_515) (Nat.mul (nat_lit 100) ec51394_2794_1_494) (cse_217 ec51394_2794_1_139 ec51394_2794_1_515 (nat_lit 2139) (cse_208 ec51394_2794_1_0 ec51394_2794_1_139 cse_54 cse_432)) (cse_223 cse_7 ec51394_2794_1_494 (nat_lit 100) (cse_213 (nat_lit 1) cse_7 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 21756)) cse_443)) (nat_lit 0) (@Eq.refl Bool Bool.true) (cse_225 ec51394_2794_1_758 ec51394_2794_1_1154 Bool.false Bool.true (cse_226 ec51394_2794_1_729 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE cse_214 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_2794_1_225 (nat_lit 0) ec51394_2794_1_653 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM cse_214)
    (cse_208 ec51394_2794_1_85 ec51394_2794_1_225 cse_92 cse_380) ec51394_2794_1_506)) (cse_225 ec51394_2794_1_943 ec51394_2794_1_1016 Bool.true Bool.true (cse_226 ec51394_2794_1_920 Bool.true (nat_lit 30) (cse_221 ec51394_2794_1_231 ec51394_2794_1_784 ec51394_2794_1_644 ec51394_2794_1_738 (cse_223 ec51394_2794_1_139 ec51394_2794_1_594 (nat_lit 69) (cse_213 ec51394_2794_1_0 ec51394_2794_1_139 cse_54 cse_432)) (cse_217 ec51394_2794_1_769 ec51394_2794_1_712 (nat_lit 100) (cse_208 ec51394_2794_1_179 ec51394_2794_1_769 cse_136 cse_212)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (cse_226 ec51394_2794_1_997 Bool.true (nat_lit 99) (cse_221 (ec51394_2794_1_291 ec51394_2794_1_780) cse_7 ec51394_2794_1_922 ec51394_2794_1_473 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM cse_214 ec51394_2794_1_225 ec51394_2794_1_780 ec51394_2794_1_656 ec51394_2794_1_745 (cse_213 ec51394_2794_1_85 ec51394_2794_1_225 cse_92 cse_380) (cse_223 ec51394_2794_1_769 ec51394_2794_1_708 (nat_lit 31) (cse_213 ec51394_2794_1_179 ec51394_2794_1_769 cse_136 cse_212))) (cse_208 (nat_lit 1) cse_7 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 21756)) cse_443) (ec51394_2794_1_63 (nat_lit 31) (nat_lit 0) ec51394_2794_1_139 cse_3 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 8796093024708) ec51394_2794_1_81 cse_20 (Nat.add ec51394_2794_1_770 ec51394_2794_1_509) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale
    (nat_lit 2147483648) ec51394_2794_1_139) cse_3 (Nat.mul (nat_lit 2147483648) ec51394_2794_1_166) (ec51394_2794_1_132 ec51394_2794_1_23) (cse_65 ec51394_2794_1_139 ec51394_2794_1_166 (nat_lit 2147483648) cse_363) (cse_43 ec51394_2794_1_23 cse_3 ec51394_2794_1_374 cse_48) (nat_lit 624) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_59 ec51394_2794_1_770 ec51394_2794_1_509 Bool.true Bool.true (cse_66 ec51394_2794_1_235 cse_9 ec51394_2794_1_267 ec51394_2794_1_479 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM cse_59 ec51394_2794_1_139 ec51394_2794_1_175 (nat_lit 2199023255552) (cse_43 (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8796093024708)) cse_262)) (cse_65 cse_3 ec51394_2794_1_263 (nat_lit 625) (cse_50 ec51394_2794_1_23 cse_3 ec51394_2794_1_374 cse_48)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 70368744197668) ec51394_2794_1_168 cse_132 (Nat.add ec51394_2794_1_777 ec51394_2794_1_828) ec51394_2794_1_235 cse_9 (Nat.mul (nat_lit 2199023255552) ec51394_2794_1_308) (Nat.mul (nat_lit 625) ec51394_2794_1_616) (cse_169 ec51394_2794_1_139 ec51394_2794_1_308 (nat_lit 2199023255552) (cse_147 (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 70368744197668)) cse_399)) (cse_160 cse_3 ec51394_2794_1_616 (nat_lit 625) (cse_150 ec51394_2794_1_109 cse_3 cse_37 cse_148)) (nat_lit 7) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_157 ec51394_2794_1_777 ec51394_2794_1_828 Bool.true Bool.false
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT cse_157 ec51394_2794_1_209 cse_6 ec51394_2794_1_486 ec51394_2794_1_487 (cse_160 ec51394_2794_1_139 ec51394_2794_1_334 (nat_lit 17592186044416) (cse_150 (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 70368744197668)) cse_399)) (cse_147 ec51394_2794_1_50 cse_6 ec51394_2794_1_428 cse_366) (cse_11 ec51394_2794_1_209 (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (cse_10 ec51394_2794_1_209) cse_18 ec51394_2794_1_891 (ec51394_2794_1_106 (nat_lit 44) cse_6 ec51394_2794_1_139 cse_462) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 3147320) ec51394_2794_1_339 cse_68 (Nat.add ec51394_2794_1_1036 ec51394_2794_1_1034) ec51394_2794_1_891 cse_18 (Nat.add ec51394_2794_1_582 ec51394_2794_1_722) (ec51394_2794_1_360 ec51394_2794_1_156) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP cse_94 ec51394_2794_1_225 ec51394_2794_1_783 ec51394_2794_1_582 ec51394_2794_1_722 (cse_111 ec51394_2794_1_30 ec51394_2794_1_225 ec51394_2794_1_463 cse_369) (cse_115 ec51394_2794_1_769 ec51394_2794_1_639 (nat_lit 44) (cse_111 ec51394_2794_1_104 ec51394_2794_1_769 ec51394_2794_1_791 cse_357))) (cse_96 ec51394_2794_1_156 cse_18 ec51394_2794_1_1029 cse_103) (nat_lit 10239) (@Eq.refl Bool Bool.true) (cse_120 ec51394_2794_1_1036 ec51394_2794_1_1034 Bool.true Bool.true (cse_120 ec51394_2794_1_736 ec51394_2794_1_908 Bool.false Bool.true (cse_118 ec51394_2794_1_680 Bool.false (nat_lit 10239) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE cse_94 ec51394_2794_1_225 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_2794_1_564
    (nat_lit 0) (cse_96 ec51394_2794_1_30 ec51394_2794_1_225 ec51394_2794_1_463 cse_369) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP cse_94) ec51394_2794_1_512)) (cse_118 ec51394_2794_1_877 Bool.true (nat_lit 45055) (cse_112 ec51394_2794_1_778 ec51394_2794_1_212 ec51394_2794_1_705 ec51394_2794_1_554 (cse_114 ec51394_2794_1_769 ec51394_2794_1_669 (nat_lit 10) (cse_96 ec51394_2794_1_104 ec51394_2794_1_769 ec51394_2794_1_791 cse_357)) (cse_115 ec51394_2794_1_139 ec51394_2794_1_452 (nat_lit 7) cse_422) ec51394_2794_1_1238))) (cse_120 ec51394_2794_1_932 ec51394_2794_1_690 Bool.true Bool.true (cse_118 ec51394_2794_1_894 Bool.true (nat_lit 9) (cse_112 ec51394_2794_1_224 cse_33 ec51394_2794_1_536 ec51394_2794_1_755 (cse_114 ec51394_2794_1_139 ec51394_2794_1_454 (nat_lit 31579) (cse_96 (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3147320)) cse_384)) (cse_115 cse_18 ec51394_2794_1_707 (nat_lit 1024) (cse_111 ec51394_2794_1_156 cse_18 ec51394_2794_1_1029 cse_103)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 132460) ec51394_2794_1_167 cse_205 (Nat.add ec51394_2794_1_793 ec51394_2794_1_855) ec51394_2794_1_224 cse_33 (Nat.mul (nat_lit 31579) ec51394_2794_1_276) (Nat.mul (nat_lit 1024) ec51394_2794_1_565) (cse_259 ec51394_2794_1_139 ec51394_2794_1_276 (nat_lit 31579) (cse_249 (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 132460)) cse_434)) (cse_255 cse_18 ec51394_2794_1_565
    (nat_lit 1024) (cse_227 ec51394_2794_1_96 cse_18 cse_74 cse_253)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_229 ec51394_2794_1_793 ec51394_2794_1_855 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT cse_229 ec51394_2794_1_224 cse_60 ec51394_2794_1_466 ec51394_2794_1_620 (cse_255 ec51394_2794_1_139 ec51394_2794_1_270 (nat_lit 31579) (cse_227 (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 132460)) cse_434)) (cse_259 cse_25 ec51394_2794_1_440 (nat_lit 512) (cse_249 ec51394_2794_1_57 cse_25 ec51394_2794_1_385 cse_389)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 484871680) ec51394_2794_1_331 cse_318 (Nat.add ec51394_2794_1_926 ec51394_2794_1_1148) ec51394_2794_1_224 cse_60 (Nat.mul (nat_lit 31579) ec51394_2794_1_491) (Nat.mul (nat_lit 512) ec51394_2794_1_626) (cse_356 (nat_lit 31579) cse_456) (cse_352 cse_25 ec51394_2794_1_626 (nat_lit 512) (cse_328 ec51394_2794_1_13 cse_25 ec51394_2794_1_460 cse_445)) (nat_lit 3199) (@Eq.refl Bool Bool.true) (cse_349 ec51394_2794_1_926 ec51394_2794_1_1148 Bool.true Bool.true (cse_341 ec51394_2794_1_899 Bool.true (nat_lit 2559) (cse_345 ec51394_2794_1_145 ec51394_2794_1_213 ec51394_2794_1_748 ec51394_2794_1_563 (cse_352 ec51394_2794_1_62 ec51394_2794_1_720 (nat_lit 640) (cse_328 ec51394_2794_1_189 ec51394_2794_1_62 cse_242 cse_338)) (cse_356 (nat_lit 5957) cse_456) ec51394_2794_1_1244)) (cse_349 ec51394_2794_1_913 ec51394_2794_1_1018 Bool.true Bool.false
    (cse_341 ec51394_2794_1_876 Bool.true (nat_lit 639) (cse_345 ec51394_2794_1_258 cse_75 ec51394_2794_1_561 ec51394_2794_1_695 (cse_352 ec51394_2794_1_139 ec51394_2794_1_398 (nat_lit 181723) (cse_328 (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 484871680)) cse_450)) (cse_342 cse_56 ec51394_2794_1_675 (nat_lit 2560) (cse_326 ec51394_2794_1_78 cse_56 cse_77 cse_426)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 747372) ec51394_2794_1_169 cse_237 (Nat.add ec51394_2794_1_806 ec51394_2794_1_835) ec51394_2794_1_258 cse_75 (Nat.mul (nat_lit 181723) ec51394_2794_1_273) (Nat.mul (nat_lit 2560) ec51394_2794_1_589) (cse_319 ec51394_2794_1_139 ec51394_2794_1_273 (nat_lit 181723) (cse_288 (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 747372)) cse_438)) (cse_311 cse_56 ec51394_2794_1_589 (nat_lit 2560) (cse_291 ec51394_2794_1_100 cse_56 cse_76 cse_280)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_268 ec51394_2794_1_806 ec51394_2794_1_835 Bool.true Bool.true (cse_294 ec51394_2794_1_258 cse_58 ec51394_2794_1_415 ec51394_2794_1_530 (cse_311 ec51394_2794_1_139 ec51394_2794_1_296 (nat_lit 181723) (cse_291 (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 747372)) cse_438)) (cse_319 cse_22 ec51394_2794_1_416 (nat_lit 2560) (cse_288 ec51394_2794_1_14 cse_22 ec51394_2794_1_461 cse_398))
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12503040) ec51394_2794_1_300 cse_236 (Nat.add ec51394_2794_1_927 ec51394_2794_1_1144) ec51394_2794_1_258 cse_58 (Nat.mul (nat_lit 181723) ec51394_2794_1_468) (Nat.mul (nat_lit 2560) ec51394_2794_1_622) (cse_323 (nat_lit 181723) cse_454) (cse_313 cse_22 ec51394_2794_1_622 (nat_lit 2560) (cse_269 ec51394_2794_1_6 cse_22 ec51394_2794_1_389 cse_439)) (nat_lit 15) (@Eq.refl Bool Bool.true) (cse_299 ec51394_2794_1_927 ec51394_2794_1_1144 Bool.true Bool.true (cse_306 ec51394_2794_1_896 Bool.true (nat_lit 2559) (cse_315 ec51394_2794_1_238 cse_27 ec51394_2794_1_624 ec51394_2794_1_740 (cse_313 ec51394_2794_1_139 ec51394_2794_1_464 (nat_lit 1173) (cse_269 (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12503040)) cse_448)) (cse_297 cse_12 ec51394_2794_1_727 (nat_lit 16) (cse_292 ec51394_2794_1_154 cse_12 cse_129 cse_273)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 20048) ec51394_2794_1_195 cse_149 (Nat.add ec51394_2794_1_831 ec51394_2794_1_853) ec51394_2794_1_238 cse_27 (Nat.mul (nat_lit 1173) ec51394_2794_1_322) (Nat.mul (nat_lit 16) ec51394_2794_1_543) (cse_193 ec51394_2794_1_139 ec51394_2794_1_322 (nat_lit 1173) (cse_173 (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20048)) cse_427)) (cse_204 cse_12 ec51394_2794_1_543 (nat_lit 16) (cse_189 ec51394_2794_1_115 cse_12 cse_32 cse_178)) (nat_lit 3) (@Eq.refl Bool Bool.true)
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_190 ec51394_2794_1_831 ec51394_2794_1_853 Bool.true Bool.false (cse_196 ec51394_2794_1_801 Bool.true (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT cse_190 ec51394_2794_1_238 cse_19 ec51394_2794_1_472 ec51394_2794_1_549 (cse_204 ec51394_2794_1_139 ec51394_2794_1_265 (nat_lit 1173) (cse_189 (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20048)) cse_427)) (cse_193 cse_7 ec51394_2794_1_503 (nat_lit 64) (cse_173 ec51394_2794_1_21 cse_7 ec51394_2794_1_459 cse_377)) (ec51394_2794_1_337 cse_80 (Nat.add ec51394_2794_1_850 ec51394_2794_1_812) ec51394_2794_1_238 cse_19 (Nat.mul (nat_lit 1173) ec51394_2794_1_493) (Nat.mul (nat_lit 64) ec51394_2794_1_338) (cse_102 ec51394_2794_1_139 ec51394_2794_1_493 (nat_lit 1173) (cse_89 ec51394_2794_1_33 ec51394_2794_1_139 cse_26 cse_360)) (cse_95 cse_7 ec51394_2794_1_338 (nat_lit 64) (cse_86 (nat_lit 1) cse_7 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5204)) cse_379)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_85 ec51394_2794_1_850 ec51394_2794_1_812 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT cse_85 ec51394_2794_1_238 ec51394_2794_1_956 ec51394_2794_1_583 ec51394_2794_1_666 (cse_95 ec51394_2794_1_139 ec51394_2794_1_435 (nat_lit 1173) (cse_86 ec51394_2794_1_33 ec51394_2794_1_139 cse_26 cse_360)) (cse_102 ec51394_2794_1_942 ec51394_2794_1_540
    (nat_lit 64) (cse_89 ec51394_2794_1_98 ec51394_2794_1_942 cse_42 cse_87)) (ec51394_2794_1_337 ec51394_2794_1_1123 (Nat.add ec51394_2794_1_827 ec51394_2794_1_830) ec51394_2794_1_238 ec51394_2794_1_956 (Nat.mul (nat_lit 1173) ec51394_2794_1_336) (Nat.mul (nat_lit 64) ec51394_2794_1_435) (ec51394_2794_1_1135 ec51394_2794_1_139 ec51394_2794_1_336 (nat_lit 1173) (ec51394_2794_1_1130 (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5204)) ec51394_2794_1_1229)) (ec51394_2794_1_1137 ec51394_2794_1_942 ec51394_2794_1_435 (nat_lit 64) (ec51394_2794_1_1133 ec51394_2794_1_33 ec51394_2794_1_942 ec51394_2794_1_417 ec51394_2794_1_1211)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec51394_2794_1_1132 ec51394_2794_1_827 ec51394_2794_1_830 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec51394_2794_1_1132 ec51394_2794_1_238 ec51394_2794_1_117 ec51394_2794_1_465 ec51394_2794_1_666 (ec51394_2794_1_1137 ec51394_2794_1_139 ec51394_2794_1_338 (nat_lit 1173) (ec51394_2794_1_1133 (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5204)) ec51394_2794_1_1229)) (ec51394_2794_1_1135 ec51394_2794_1_59 ec51394_2794_1_540 (nat_lit 64) (ec51394_2794_1_1130 ec51394_2794_1_98 ec51394_2794_1_59 ec51394_2794_1_1042 ec51394_2794_1_1131)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 18130000) ec51394_2794_1_289 ec51394_2794_1_983
    (Nat.add ec51394_2794_1_888 ec51394_2794_1_1151) ec51394_2794_1_238 ec51394_2794_1_117 (Nat.mul (nat_lit 1173) ec51394_2794_1_490) (Nat.mul (nat_lit 64) ec51394_2794_1_719) (ec51394_2794_1_1066 ec51394_2794_1_139 ec51394_2794_1_490 (nat_lit 1173) (ec51394_2794_1_1054 (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18130000)) ec51394_2794_1_1224)) (ec51394_2794_1_1070 ec51394_2794_1_59 ec51394_2794_1_719 (nat_lit 64) (ec51394_2794_1_1060 ec51394_2794_1_149 ec51394_2794_1_59 ec51394_2794_1_869 ec51394_2794_1_1053)) (nat_lit 2499) (@Eq.refl Bool Bool.true) (ec51394_2794_1_1073 ec51394_2794_1_888 ec51394_2794_1_1151 Bool.true Bool.true (ec51394_2794_1_1062 ec51394_2794_1_844 Bool.true (nat_lit 12799) (ec51394_2794_1_1075 ec51394_2794_1_231 ec51394_2794_1_134 ec51394_2794_1_550 ec51394_2794_1_664 (ec51394_2794_1_1129 (nat_lit 69) ec51394_2794_1_1231) (ec51394_2794_1_1066 ec51394_2794_1_65 ec51394_2794_1_601 (nat_lit 100) (ec51394_2794_1_1054 ec51394_2794_1_54 ec51394_2794_1_65 ec51394_2794_1_423 ec51394_2794_1_1215)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1076) ec51394_2794_1_165 ec51394_2794_1_1007 (Nat.add ec51394_2794_1_842 ec51394_2794_1_811) ec51394_2794_1_231 ec51394_2794_1_134 (Nat.mul (nat_lit 69) ec51394_2794_1_412) (Nat.mul (nat_lit 100) ec51394_2794_1_304) (ec51394_2794_1_1101 ec51394_2794_1_139 ec51394_2794_1_412 (nat_lit 69) (ec51394_2794_1_1096 ec51394_2794_1_41 ec51394_2794_1_139 ec51394_2794_1_298 ec51394_2794_1_1198))
    (ec51394_2794_1_1100 ec51394_2794_1_65 ec51394_2794_1_304 (nat_lit 100) (ec51394_2794_1_1079 (nat_lit 1) ec51394_2794_1_65 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec51394_2794_1_1212)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec51394_2794_1_1083 ec51394_2794_1_842 ec51394_2794_1_811 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec51394_2794_1_1083 ec51394_2794_1_231 ec51394_2794_1_784 ec51394_2794_1_587 ec51394_2794_1_655 (ec51394_2794_1_1100 ec51394_2794_1_139 ec51394_2794_1_419 (nat_lit 69) (ec51394_2794_1_1079 ec51394_2794_1_41 ec51394_2794_1_139 ec51394_2794_1_298 ec51394_2794_1_1198)) (ec51394_2794_1_1101 ec51394_2794_1_769 ec51394_2794_1_588 (nat_lit 100) (ec51394_2794_1_1096 ec51394_2794_1_107 ec51394_2794_1_769 ec51394_2794_1_762 ec51394_2794_1_1080)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec51394_2794_1_1083 ec51394_2794_1_787 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec51394_2794_1_1083 ec51394_2794_1_769 ec51394_2794_1_65 ec51394_2794_1_574 ec51394_2794_1_302 (ec51394_2794_1_1079 ec51394_2794_1_107 ec51394_2794_1_769 ec51394_2794_1_762 ec51394_2794_1_1080) (ec51394_2794_1_1096 (nat_lit 1) ec51394_2794_1_65 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec51394_2794_1_1212) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)))))))
    (ec51394_2794_1_1073 ec51394_2794_1_917 ec51394_2794_1_1032 Bool.true Bool.false (ec51394_2794_1_1062 ec51394_2794_1_880 Bool.true (nat_lit 99) (ec51394_2794_1_1075 ec51394_2794_1_203 ec51394_2794_1_116 ec51394_2794_1_621 ec51394_2794_1_697 (ec51394_2794_1_1129 (nat_lit 20493) ec51394_2794_1_1231) (ec51394_2794_1_1066 ec51394_2794_1_66 ec51394_2794_1_638 (nat_lit 1600) (ec51394_2794_1_1054 ec51394_2794_1_110 ec51394_2794_1_66 ec51394_2794_1_768 ec51394_2794_1_1192)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1116576) ec51394_2794_1_185 ec51394_2794_1_873 (Nat.add ec51394_2794_1_854 ec51394_2794_1_861) ec51394_2794_1_203 ec51394_2794_1_116 (Nat.mul (nat_lit 20493) ec51394_2794_1_278) (Nat.mul (nat_lit 1600) ec51394_2794_1_379) (ec51394_2794_1_974 ec51394_2794_1_139 ec51394_2794_1_278 (nat_lit 20493) (ec51394_2794_1_952 (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1116576)) ec51394_2794_1_1201)) (ec51394_2794_1_971 ec51394_2794_1_66 ec51394_2794_1_379 (nat_lit 1600) (ec51394_2794_1_955 ec51394_2794_1_18 ec51394_2794_1_66 ec51394_2794_1_443 ec51394_2794_1_1167)) (nat_lit 7) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec51394_2794_1_964 ec51394_2794_1_854 ec51394_2794_1_861 Bool.true Bool.false (ec51394_2794_1_977 ec51394_2794_1_821 Bool.true (nat_lit 7) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec51394_2794_1_964 ec51394_2794_1_203 ec51394_2794_1_137 ec51394_2794_1_426 ec51394_2794_1_660
    (ec51394_2794_1_971 ec51394_2794_1_139 ec51394_2794_1_299 (nat_lit 20493) (ec51394_2794_1_955 (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1116576)) ec51394_2794_1_1201)) (ec51394_2794_1_974 ec51394_2794_1_61 ec51394_2794_1_519 (nat_lit 12800) (ec51394_2794_1_952 ec51394_2794_1_105 ec51394_2794_1_61 ec51394_2794_1_767 ec51394_2794_1_950)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 503944) ec51394_2794_1_183 ec51394_2794_1_1010 (Nat.add ec51394_2794_1_837 ec51394_2794_1_890) ec51394_2794_1_203 ec51394_2794_1_137 (Nat.mul (nat_lit 20493) ec51394_2794_1_312) (Nat.mul (nat_lit 12800) ec51394_2794_1_584) (ec51394_2794_1_1103 ec51394_2794_1_139 ec51394_2794_1_312 (nat_lit 20493) (ec51394_2794_1_1098 (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec51394_2794_1_1220)) (ec51394_2794_1_1106 ec51394_2794_1_61 ec51394_2794_1_584 (nat_lit 12800) (ec51394_2794_1_1084 ec51394_2794_1_77 ec51394_2794_1_61 ec51394_2794_1_937 ec51394_2794_1_1081)) (nat_lit 1) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec51394_2794_1_1097 ec51394_2794_1_837 ec51394_2794_1_890 Bool.true Bool.false (ec51394_2794_1_1105 ec51394_2794_1_809 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec51394_2794_1_1097 ec51394_2794_1_231 ec51394_2794_1_784 ec51394_2794_1_481 ec51394_2794_1_556 (ec51394_2794_1_1106 ec51394_2794_1_139 ec51394_2794_1_288
    (nat_lit 69) (ec51394_2794_1_1084 (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec51394_2794_1_1220)) (ec51394_2794_1_1103 ec51394_2794_1_769 ec51394_2794_1_477 (nat_lit 100) (ec51394_2794_1_1098 ec51394_2794_1_25 ec51394_2794_1_769 ec51394_2794_1_447 ec51394_2794_1_1200)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec51394_2794_1_1105 ec51394_2794_1_848 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec51394_2794_1_1097 ec51394_2794_1_774 ec51394_2794_1_127 ec51394_2794_1_520 ec51394_2794_1_640 (ec51394_2794_1_1106 ec51394_2794_1_769 ec51394_2794_1_384 (nat_lit 594) (ec51394_2794_1_1084 ec51394_2794_1_25 ec51394_2794_1_769 ec51394_2794_1_447 ec51394_2794_1_1200)) (ec51394_2794_1_1103 ec51394_2794_1_61 ec51394_2794_1_618 (nat_lit 256) (ec51394_2794_1_1098 ec51394_2794_1_77 ec51394_2794_1_61 ec51394_2794_1_937 ec51394_2794_1_1081)) ec51394_2794_1_514)))))) (ec51394_2794_1_977 ec51394_2794_1_818 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec51394_2794_1_964 ec51394_2794_1_129 ec51394_2794_1_66 ec51394_2794_1_657 ec51394_2794_1_467 (ec51394_2794_1_971 ec51394_2794_1_61 ec51394_2794_1_559 (nat_lit 8) (ec51394_2794_1_955 ec51394_2794_1_105 ec51394_2794_1_61 ec51394_2794_1_767 ec51394_2794_1_950)) (ec51394_2794_1_952 ec51394_2794_1_18 ec51394_2794_1_66 ec51394_2794_1_443 ec51394_2794_1_1167) ec51394_2794_1_219)))))) (ec51394_2794_1_1062 ec51394_2794_1_1012 Bool.false
    (nat_lit 159999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec51394_2794_1_1059 ec51394_2794_1_439 ec51394_2794_1_59 ec51394_2794_1_865 ec51394_2794_1_721 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec51394_2794_1_1059 ec51394_2794_1_140 ec51394_2794_1_66 ec51394_2794_1_650 ec51394_2794_1_641 (ec51394_2794_1_1070 ec51394_2794_1_65 ec51394_2794_1_586 (nat_lit 8) (ec51394_2794_1_1060 ec51394_2794_1_54 ec51394_2794_1_65 ec51394_2794_1_423 ec51394_2794_1_1215)) (ec51394_2794_1_1060 ec51394_2794_1_110 ec51394_2794_1_66 ec51394_2794_1_768 ec51394_2794_1_1192)) (ec51394_2794_1_1054 ec51394_2794_1_149 ec51394_2794_1_59 ec51394_2794_1_869 ec51394_2794_1_1053) ec51394_2794_1_511)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec51394_2794_1_1132 ec51394_2794_1_794 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec51394_2794_1_1132 ec51394_2794_1_59 ec51394_2794_1_942 ec51394_2794_1_517 ec51394_2794_1_493 (ec51394_2794_1_1133 ec51394_2794_1_98 ec51394_2794_1_59 ec51394_2794_1_1042 ec51394_2794_1_1131) (ec51394_2794_1_1130 ec51394_2794_1_33 ec51394_2794_1_942 ec51394_2794_1_417 ec51394_2794_1_1211) ec51394_2794_1_1128))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul cse_85 ec51394_2794_1_781 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE cse_85 ec51394_2794_1_942 cse_7 ec51394_2794_1_517 ec51394_2794_1_336 (cse_86 ec51394_2794_1_98 ec51394_2794_1_942 cse_42 cse_87) (cse_89 (nat_lit 1) cse_7 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil
    (nat_lit 5204)) cse_379) cse_23)))))) (cse_196 ec51394_2794_1_820 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev cse_190 cse_17 cse_12 ec51394_2794_1_526 ec51394_2794_1_562 (cse_204 cse_7 ec51394_2794_1_495 (nat_lit 4) (cse_189 ec51394_2794_1_21 cse_7 ec51394_2794_1_459 cse_377)) (cse_173 ec51394_2794_1_115 cse_12 cse_32 cse_178) cse_41)))))) (cse_299 ec51394_2794_1_911 ec51394_2794_1_1023 Bool.true Bool.false (cse_306 ec51394_2794_1_871 Bool.true (nat_lit 15) (cse_315 ec51394_2794_1_335 ec51394_2794_1_118 ec51394_2794_1_557 ec51394_2794_1_714 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM cse_270 ec51394_2794_1_213 ec51394_2794_1_557 (cse_323 (nat_lit 5957) cse_454)) (cse_297 ec51394_2794_1_60 ec51394_2794_1_686 (nat_lit 2560) (cse_292 ec51394_2794_1_84 ec51394_2794_1_60 cse_72 cse_394)) ec51394_2794_1_1243)) (cse_306 ec51394_2794_1_1002 Bool.false (nat_lit 40959) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev cse_270 cse_21 cse_22 ec51394_2794_1_907 ec51394_2794_1_575 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM cse_270 cse_12 ec51394_2794_1_60 ec51394_2794_1_723 ec51394_2794_1_672 (cse_269 ec51394_2794_1_154 cse_12 cse_129 cse_273) (cse_269 ec51394_2794_1_84 ec51394_2794_1_60 cse_72 cse_394)) (cse_292 ec51394_2794_1_6 cse_22 ec51394_2794_1_389 cse_439) cse_368)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul cse_268 ec51394_2794_1_807 Bool.true (nat_lit 2559) (cse_294 cse_22 cse_56 ec51394_2794_1_401 ec51394_2794_1_605
    (cse_291 ec51394_2794_1_14 cse_22 ec51394_2794_1_461 cse_398) (cse_288 ec51394_2794_1_100 cse_56 cse_76 cse_280) cse_1_1)))))) (cse_341 ec51394_2794_1_1005 Bool.false (nat_lit 1638399) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq cse_331 cse_56 cse_49 ec51394_2794_1_671 ec51394_2794_1_863 (cse_328 ec51394_2794_1_78 cse_56 cse_77 cse_426) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP cse_331 cse_25 ec51394_2794_1_62 ec51394_2794_1_602 ec51394_2794_1_715 (cse_326 ec51394_2794_1_13 cse_25 ec51394_2794_1_460 cse_445) (cse_326 ec51394_2794_1_189 ec51394_2794_1_62 cse_242 cse_338)) cse_2)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul cse_229 ec51394_2794_1_823 Bool.false (nat_lit 511) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq cse_229 cse_25 cse_36 ec51394_2794_1_436 ec51394_2794_1_636 (cse_227 ec51394_2794_1_57 cse_25 ec51394_2794_1_385 cse_389) (cse_259 cse_18 ec51394_2794_1_534 (nat_lit 2) (cse_249 ec51394_2794_1_96 cse_18 cse_74 cse_253)) cse_69)))))) (cse_118 ec51394_2794_1_604 Bool.true (nat_lit 397) (cse_112 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_2794_1_139 (nat_lit 0) ec51394_2794_1_452 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM cse_94) cse_422 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq cse_157 cse_6 cse_8 ec51394_2794_1_444 ec51394_2794_1_634 (cse_150 ec51394_2794_1_50 cse_6 ec51394_2794_1_428 cse_366) (cse_169 cse_3 ec51394_2794_1_573 (nat_lit 5000)
    (cse_147 ec51394_2794_1_109 cse_3 cse_37 cse_148)) cse_31)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul cse_59 ec51394_2794_1_307 Bool.true (nat_lit 856845975551) (cse_66 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_2794_1_139 (nat_lit 0) ec51394_2794_1_166 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM cse_59) cse_363 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))))))))))) (cse_201 ec51394_2794_1_819 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev cse_188 cse_17 cse_12 ec51394_2794_1_599 ec51394_2794_1_607 (cse_198 cse_7 ec51394_2794_1_406 (nat_lit 4) (cse_183 ec51394_2794_1_8 cse_7 ec51394_2794_1_496 cse_375)) (cse_179 ec51394_2794_1_68 cse_12 cse_35 cse_176) cse_41)))))) (cse_312 ec51394_2794_1_912 ec51394_2794_1_1015 Bool.true Bool.false (cse_304 ec51394_2794_1_874 Bool.true (nat_lit 24) (cse_305 ec51394_2794_1_335 ec51394_2794_1_118 ec51394_2794_1_600 ec51394_2794_1_725 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM cse_263 ec51394_2794_1_213 ec51394_2794_1_600 (cse_320 (nat_lit 5957) cse_453)) (cse_295 ec51394_2794_1_60 ec51394_2794_1_637 (nat_lit 2560) (cse_271 ec51394_2794_1_101 ec51394_2794_1_60 cse_70 cse_393)) ec51394_2794_1_1243)) (cse_304 ec51394_2794_1_1001 Bool.false (nat_lit 63999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev cse_263 cse_21 cse_22 ec51394_2794_1_901 ec51394_2794_1_627 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM cse_263 cse_12 ec51394_2794_1_60 ec51394_2794_1_696 ec51394_2794_1_646
    (cse_284 ec51394_2794_1_173 cse_12 cse_128 cse_283) (cse_284 ec51394_2794_1_101 ec51394_2794_1_60 cse_70 cse_393)) (cse_271 ec51394_2794_1_15 cse_22 ec51394_2794_1_502 cse_441) cse_368)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul cse_272 ec51394_2794_1_798 Bool.true (nat_lit 12799) (cse_314 cse_22 cse_56 ec51394_2794_1_458 ec51394_2794_1_560 (cse_276 ec51394_2794_1_20 cse_22 ec51394_2794_1_475 cse_395) (cse_278 ec51394_2794_1_74 cse_56 cse_81 cse_290) cse_1_1)))))) (cse_344 ec51394_2794_1_1004 Bool.false (nat_lit 8191999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq cse_324 cse_56 cse_49 ec51394_2794_1_635 ec51394_2794_1_881 (cse_330 ec51394_2794_1_88 cse_56 cse_83 cse_425) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP cse_324 cse_25 ec51394_2794_1_62 ec51394_2794_1_606 ec51394_2794_1_706 (cse_332 ec51394_2794_1_5 cse_25 ec51394_2794_1_448 cse_446) (cse_332 ec51394_2794_1_182 ec51394_2794_1_62 cse_247 cse_337)) cse_2)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul cse_239 ec51394_2794_1_816 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq cse_239 cse_25 cse_36 ec51394_2794_1_391 ec51394_2794_1_682 (cse_228 ec51394_2794_1_45 cse_25 ec51394_2794_1_411 cse_387) (cse_260 cse_18 ec51394_2794_1_522 (nat_lit 2) (cse_246 ec51394_2794_1_71 cse_18 cse_79 cse_241)) cse_69)))))) (cse_122 ec51394_2794_1_535 Bool.true (nat_lit 144029) (cse_117 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_2794_1_139 (nat_lit 0) ec51394_2794_1_480
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM cse_106) cse_421 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq cse_146 cse_6 cse_8 ec51394_2794_1_489 ec51394_2794_1_677 (cse_155 ec51394_2794_1_39 cse_6 ec51394_2794_1_388 cse_367) (cse_161 cse_3 ec51394_2794_1_552 (nat_lit 5000) (cse_145 ec51394_2794_1_72 cse_3 cse_38 cse_143)) cse_31)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul cse_57 ec51394_2794_1_282 Bool.true (nat_lit 219352569741311) (cse_61 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_2794_1_139 (nat_lit 0) ec51394_2794_1_159 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM cse_57) cse_361 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))))))))))) (cse_202 ec51394_2794_1_825 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev cse_172 cse_17 cse_12 ec51394_2794_1_578 ec51394_2794_1_609 (cse_197 cse_7 ec51394_2794_1_471 (nat_lit 4) (cse_181 ec51394_2794_1_36 cse_7 ec51394_2794_1_394 cse_376)) (cse_175 ec51394_2794_1_111 cse_12 cse_40 cse_184) cse_41)))))) (cse_307 ec51394_2794_1_916 ec51394_2794_1_1019 Bool.true Bool.false (cse_308 ec51394_2794_1_870 Bool.true (nat_lit 24) (cse_317 ec51394_2794_1_335 ec51394_2794_1_118 ec51394_2794_1_555 ec51394_2794_1_731 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM cse_287 ec51394_2794_1_213 ec51394_2794_1_555 (cse_322 (nat_lit 5957) cse_455)) (cse_302 ec51394_2794_1_60 ec51394_2794_1_642 (nat_lit 2560)
    (cse_266 ec51394_2794_1_82 ec51394_2794_1_60 cse_71 cse_397)) ec51394_2794_1_1243)) (cse_308 ec51394_2794_1_1006 Bool.false (nat_lit 63999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev cse_287 cse_21 cse_22 ec51394_2794_1_900 ec51394_2794_1_585 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM cse_287 cse_12 ec51394_2794_1_60 ec51394_2794_1_704 ec51394_2794_1_659 (cse_274 ec51394_2794_1_176 cse_12 cse_127 cse_289) (cse_274 ec51394_2794_1_82 ec51394_2794_1_60 cse_71 cse_397)) (cse_266 ec51394_2794_1_49 cse_22 ec51394_2794_1_438 cse_440) cse_368)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul cse_277 ec51394_2794_1_805 Bool.true (nat_lit 12799) (cse_303 cse_22 cse_56 ec51394_2794_1_430 ec51394_2794_1_596 (cse_286 ec51394_2794_1_56 cse_22 ec51394_2794_1_476 cse_396) (cse_267 ec51394_2794_1_102 cse_56 cse_82 cse_279) cse_1_1)))))) (cse_351 ec51394_2794_1_1003 Bool.false (nat_lit 8191999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq cse_335 cse_56 cse_49 ec51394_2794_1_667 ec51394_2794_1_864 (cse_336 ec51394_2794_1_92 cse_56 cse_84 cse_424) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP cse_335 cse_25 ec51394_2794_1_62 ec51394_2794_1_551 ec51394_2794_1_718 (cse_329 ec51394_2794_1_35 cse_25 ec51394_2794_1_457 cse_444) (cse_329 ec51394_2794_1_196 ec51394_2794_1_62 cse_251 cse_333)) cse_2)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul cse_254 ec51394_2794_1_829 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq cse_254 cse_25 cse_36 ec51394_2794_1_409 ec51394_2794_1_668
    (cse_240 ec51394_2794_1_2 cse_25 ec51394_2794_1_402 cse_388) (cse_258 cse_18 ec51394_2794_1_597 (nat_lit 2) (cse_248 ec51394_2794_1_87 cse_18 cse_73 cse_233)) cse_69)))))) (cse_116 ec51394_2794_1_612 Bool.true (nat_lit 819869) (cse_121 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_2794_1_139 (nat_lit 0) ec51394_2794_1_455 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM cse_110) cse_423 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))))))))))))))))))) (@Eq.refl Bool Bool.true))

omit h in
theorem _root_.ec51394_2886_1_59 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec51394_2886_1_47 ec51394_2886_1_14) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec51394_2886_1_14) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec51394_2886_1_14) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec51394_2886_1_47 ec51394_2886_1_14 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

omit h in
theorem _root_.ec51394_2886_1_104 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400000004) ec51394_2886_1_16 ec51394_2886_1_92 ec51394_2886_1_16 ec51394_2886_1_92 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 400000004) ec51394_2886_1_16 ec51394_2886_1_92

omit h in
theorem _root_.ec51394_2886_1_105 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400000004) ec51394_2886_1_16 ec51394_2886_1_92 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 400000004) ec51394_2886_1_16 ec51394_2886_1_92) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec51394_2886_1_16 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 400000004) ec51394_2886_1_16 ec51394_2886_1_92

omit h in
theorem _root_.ec51394_2886_1_107 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400000004) ec51394_2886_1_16 ec51394_2886_1_92 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 400000004) ec51394_2886_1_16 ec51394_2886_1_92) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec51394_2886_1_16 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 400000004) ec51394_2886_1_16 ec51394_2886_1_92

omit h in
theorem _root_.ec51394_2886_1_147 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400000004) ec51394_2886_1_16 ec51394_2886_1_92 ec51394_2886_1_1 ec51394_2886_1_38 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 400000004) ec51394_2886_1_16 ec51394_2886_1_92 ec51394_2886_1_1 ec51394_2886_1_69 ec51394_2886_1_38 ec51394_2886_1_104

omit h in
theorem _root_.ec51394_2886_1_163 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_2886_1_69 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 400000004) ec51394_2886_1_16 ec51394_2886_1_92 (Nat.add ec51394_2886_1_43 ec51394_2886_1_50) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_2886_1_69 (nat_lit 0) (ec51394_2886_1_19 ec51394_2886_1_1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec51394_2886_1_102) (ec51394_2886_1_105 ec51394_2886_1_1 ec51394_2886_1_69 ec51394_2886_1_38 ec51394_2886_1_104) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec51394_2886_1_102 ec51394_2886_1_43 ec51394_2886_1_50 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec51394_2886_1_102 ec51394_2886_1_31 Bool.true (nat_lit 99999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec51394_2886_1_102 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_2886_1_20 (nat_lit 0) ec51394_2886_1_29 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec51394_2886_1_102) (ec51394_2886_1_107 (nat_lit 1) ec51394_2886_1_20 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 400000004)) ec51394_2886_1_147) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec51394_2886_1_102 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100000000) ec51394_2886_1_20) ec51394_2886_1_69 ec51394_2886_1_32 ec51394_2886_1_34 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec51394_2886_1_102 ec51394_2886_1_20 ec51394_2886_1_30 (nat_lit 100000000) (ec51394_2886_1_105 (nat_lit 1) ec51394_2886_1_20 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 400000004)) ec51394_2886_1_147)) (ec51394_2886_1_107 ec51394_2886_1_1 ec51394_2886_1_69 ec51394_2886_1_38 ec51394_2886_1_104) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec51394_2886_1_69 ec51394_2886_1_20 Bool.false (nat_lit 100000000) (nat_lit 0) ec51394_2886_1_59)))

set_option maxRecDepth 4000000 in
theorem gap : 1000 * Real.log p.B ≤ step p := by
  exact (let cse_0 := @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p;
let cse_1 := Real.log cse_0;
let cse_2 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_0;
let cse_3 := ec51394_2886_1_27 ec51394_2886_1_51 cse_1;
let cse_4 := ec51394_2886_1_42 cse_1 ec51394_2886_1_15;
let cse_5 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_2;
let cse_6 := ec51394_2886_1_27 cse_4 ec51394_2886_1_54;
let cse_7 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_3;
let cse_8 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_4;
let cse_9 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_6;
let cse_10 := OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_2886_1_69 cse_2 ec51394_2886_1_163 h;
let cse_11 := (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false cse_1 ec51394_2886_1_15 ((by decide +kernel))).2;
let cse_12 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 92276) ec51394_2886_1_17 cse_8 ec51394_2886_1_73;
let cse_13 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1) cse_6 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44));
let cse_14 := @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) cse_4 ec51394_2886_1_47;
let cse_15 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right cse_4 ec51394_2886_1_54 Bool.false (nat_lit 1) (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec51394_2886_1_47 Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10)));
let cse_16 := cse_11.1 cse_10;
let cse_17 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 92276) ec51394_2886_1_26 cse_5 cse_12;
let cse_18 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) ec51394_2886_1_4 cse_4 cse_13;
let cse_19 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 44) ec51394_2886_1_13 cse_18;
let cse_20 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 44) ec51394_2886_1_13 cse_18;
let cse_21 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 44) ec51394_2886_1_13 cse_18;
let cse_22 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec51394_2886_1_13 cse_18;
let cse_23 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 92276) ec51394_2886_1_33 ec51394_2886_1_75 cse_17;
let cse_24 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 92276) ec51394_2886_1_39 cse_9 cse_23;
let cse_25 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 92276) ec51394_2886_1_44 cse_7 cse_24;
let cse_26 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 92276) ec51394_2886_1_45 ec51394_2886_1_11 cse_25;
let cse_27 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 92276) ec51394_2886_1_46 ec51394_2886_1_8 cse_26;
let cse_28 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 92276) ec51394_2886_1_49 ec51394_2886_1_9 cse_27;
let cse_29 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 92276) ec51394_2886_1_53 ec51394_2886_1_6 cse_28;
let cse_30 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 44) ec51394_2886_1_13 cse_18 ec51394_2886_1_4 cse_4 cse_13 cse_19;
let cse_31 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 92276) ec51394_2886_1_55 ec51394_2886_1_7 cse_29;
let cse_32 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 92276) ec51394_2886_1_56 ec51394_2886_1_5 cse_31;
let cse_33 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 92276) ec51394_2886_1_57 ec51394_2886_1_10 cse_32;
let cse_34 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 92276) ec51394_2886_1_58 ec51394_2886_1_12 cse_33;
let cse_35 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 92276) ec51394_2886_1_60 cse_34;
let cse_36 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 92276) ec51394_2886_1_60 cse_34;
let cse_37 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 92276) ec51394_2886_1_60 cse_34;
let cse_38 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 92276) ec51394_2886_1_60 cse_34;
let cse_39 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 92276) ec51394_2886_1_60 cse_34;
let cse_40 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev cse_35;
let cse_41 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP cse_35;
let cse_42 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_35;
let cse_43 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul cse_35;
let cse_44 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM cse_35;
let cse_45 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM cse_35;
let cse_46 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE cse_35;
let cse_47 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT cse_35;
let cse_48 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq cse_35;
let cse_49 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP cse_35;
let cse_50 := cse_49 ec51394_2886_1_12 ec51394_2886_1_109;
let cse_51 := cse_49 ec51394_2886_1_6 ec51394_2886_1_94;
let cse_52 := cse_39 ec51394_2886_1_58 ec51394_2886_1_12 cse_33 cse_37;
let cse_53 := cse_38 ec51394_2886_1_58 ec51394_2886_1_12 cse_33 cse_37;
let cse_54 := cse_39 ec51394_2886_1_57 ec51394_2886_1_10 cse_32 cse_52;
let cse_55 := cse_39 ec51394_2886_1_56 ec51394_2886_1_5 cse_31 cse_54;
let cse_56 := cse_39 ec51394_2886_1_55 ec51394_2886_1_7 cse_29 cse_55;
let cse_57 := cse_39 ec51394_2886_1_53 ec51394_2886_1_6 cse_28 cse_56;
let cse_58 := cse_38 ec51394_2886_1_53 ec51394_2886_1_6 cse_28 cse_56;
let cse_59 := cse_39 ec51394_2886_1_49 ec51394_2886_1_9 cse_27 cse_57;
let cse_60 := cse_39 ec51394_2886_1_46 ec51394_2886_1_8 cse_26 cse_59;
let cse_61 := cse_39 ec51394_2886_1_45 ec51394_2886_1_11 cse_25 cse_60;
let cse_62 := cse_39 ec51394_2886_1_44 cse_7 cse_24 cse_61;
let cse_63 := cse_39 ec51394_2886_1_39 cse_9 cse_23 cse_62;
let cse_64 := cse_39 ec51394_2886_1_33 ec51394_2886_1_75 cse_17 cse_63;
let cse_65 := cse_39 ec51394_2886_1_26 cse_5 cse_12 cse_64;
let cse_66 := cse_38 ec51394_2886_1_26 cse_5 cse_12 cse_64;
let cse_67 := cse_39 ec51394_2886_1_17 cse_8 ec51394_2886_1_73 cse_65;
let cse_68 := cse_36 ec51394_2886_1_2 ec51394_2886_1_52 ec51394_2886_1_40 cse_67;
let cse_69 := cse_39 ec51394_2886_1_2 ec51394_2886_1_52 ec51394_2886_1_40 cse_67;
@Classical.byContradiction (@LE.le Real Real.instLE cse_3 cse_14) fun (h_1 : Not (@LE.le Real Real.instLE cse_3 cse_14)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 92276) ec51394_2886_1_60 cse_34 (Nat.add ec51394_2886_1_161 ec51394_2886_1_162) (cse_42 ec51394_2886_1_161 ec51394_2886_1_162 Bool.true Bool.false (cse_42 ec51394_2886_1_156 ec51394_2886_1_160 Bool.true Bool.false (cse_42 ec51394_2886_1_138 ec51394_2886_1_144 Bool.true Bool.true (cse_42 ec51394_2886_1_126 ec51394_2886_1_76 Bool.true Bool.true (cse_43 ec51394_2886_1_122 Bool.true (nat_lit 127) (cse_47 cse_9 cse_7 ec51394_2886_1_83 ec51394_2886_1_84 (cse_36 ec51394_2886_1_39 cse_9 cse_23 cse_62) (cse_38 ec51394_2886_1_44 cse_7 cse_24 cse_61) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false cse_6 cse_3 (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe cse_3 cse_14 h_1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 44) ec51394_2886_1_13 cse_18 (Nat.add ec51394_2886_1_41 ec51394_2886_1_48) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_6 (nat_lit 0) (ec51394_2886_1_23 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP cse_22) (cse_20 (nat_lit 1) cse_6 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) cse_30) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_22 ec51394_2886_1_41 ec51394_2886_1_48 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT cse_22 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_4 (nat_lit 0) ec51394_2886_1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM cse_22) (cse_21 ec51394_2886_1_4 cse_4 cse_13 cse_19) cse_16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev cse_22 cse_4 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) cse_6) ec51394_2886_1_35 ec51394_2886_1_37 (cse_20 ec51394_2886_1_4 cse_4 cse_13 cse_19) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP cse_22 cse_6 ec51394_2886_1_28 (nat_lit 10) (cse_21 (nat_lit 1) cse_6 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) cse_30)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear cse_6 cse_4 Bool.false (nat_lit 1) (nat_lit 9) cse_15))))))) (cse_43 ec51394_2886_1_68 Bool.true (nat_lit 5864) (cse_47 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_2886_1_20 (nat_lit 0) ec51394_2886_1_64 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM cse_35) (cse_38 (nat_lit 1) ec51394_2886_1_20 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 92276)) cse_69) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (cse_42 ec51394_2886_1_114 ec51394_2886_1_117 Bool.true Bool.false (cse_43 ec51394_2886_1_113 Bool.true (nat_lit 84) (cse_47 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec51394_2886_1_20) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec51394_2886_1_52) ec51394_2886_1_66 ec51394_2886_1_70 (cse_45 ec51394_2886_1_20 ec51394_2886_1_63 (nat_lit 69) (cse_36 (nat_lit 1) ec51394_2886_1_20 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 92276)) cse_69)) (cse_49 ec51394_2886_1_52 ec51394_2886_1_65 (nat_lit 100) (cse_38 ec51394_2886_1_2 ec51394_2886_1_52 ec51394_2886_1_40 cse_67)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (cse_43 ec51394_2886_1_115 Bool.false (nat_lit 127) (cse_40 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) cse_5) cse_8 ec51394_2886_1_79 ec51394_2886_1_71 (cse_45 cse_5 ec51394_2886_1_77 (nat_lit 4) (cse_36 ec51394_2886_1_26 cse_5 cse_12 cse_64)) (cse_38 ec51394_2886_1_17 cse_8 ec51394_2886_1_73 cse_65) cse_11.2.1)))) (cse_42 ec51394_2886_1_153 ec51394_2886_1_155 Bool.false Bool.false (cse_42 ec51394_2886_1_125 ec51394_2886_1_145 Bool.false Bool.false (cse_43 ec51394_2886_1_121 Bool.false (nat_lit 383) (cse_40 ec51394_2886_1_11 ec51394_2886_1_75 ec51394_2886_1_87 ec51394_2886_1_81 (cse_36 ec51394_2886_1_45 ec51394_2886_1_11 cse_25 cse_60) (cse_38 ec51394_2886_1_33 ec51394_2886_1_75 cse_17 cse_63) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec51394_2886_1_69 Bool.false (nat_lit 100000000) (nat_lit 1) ec51394_2886_1_59))) (cse_43 ec51394_2886_1_143 Bool.false (nat_lit 383) (cse_40 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec51394_2886_1_22 ec51394_2886_1_7) ec51394_2886_1_11 ec51394_2886_1_131 ec51394_2886_1_86 (cse_44 ec51394_2886_1_22 ec51394_2886_1_7 ec51394_2886_1_97 ec51394_2886_1_96 (cse_45 ec51394_2886_1_6 ec51394_2886_1_93 (nat_lit 8) (cse_36 ec51394_2886_1_53 ec51394_2886_1_6 cse_28 cse_56)) (cse_36 ec51394_2886_1_55 ec51394_2886_1_7 cse_29 cse_55)) (cse_38 ec51394_2886_1_45 ec51394_2886_1_11 cse_25 cse_60) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 100000000) (nat_lit 8) (nat_lit 2) (nat_lit 390625) ((by decide +kernel)) ((by decide +kernel)))))) (cse_42 ec51394_2886_1_130 ec51394_2886_1_148 Bool.false Bool.false (cse_43 ec51394_2886_1_129 Bool.false (nat_lit 127) (cse_40 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec51394_2886_1_5) ec51394_2886_1_8 ec51394_2886_1_101 ec51394_2886_1_89 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM cse_35 ec51394_2886_1_5 ec51394_2886_1_101 (cse_38 ec51394_2886_1_56 ec51394_2886_1_5 cse_31 cse_54)) (cse_38 ec51394_2886_1_46 ec51394_2886_1_8 cse_26 cse_59) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kinv Bool.false (nat_lit 10)))) (cse_43 ec51394_2886_1_146 Bool.false (nat_lit 127) (cse_48 ec51394_2886_1_9 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec51394_2886_1_25 ec51394_2886_1_10) ec51394_2886_1_91 ec51394_2886_1_132 (cse_36 ec51394_2886_1_49 ec51394_2886_1_9 cse_27 cse_57) (cse_41 ec51394_2886_1_25 ec51394_2886_1_10 ec51394_2886_1_99 ec51394_2886_1_106 (cse_51 (nat_lit 3) cse_58) (cse_38 ec51394_2886_1_57 ec51394_2886_1_10 cse_32 cse_52)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 1000) (nat_lit 3) (nat_lit 2) (nat_lit 125) ((by decide +kernel)) ((by decide +kernel)))))))) (cse_42 ec51394_2886_1_159 ec51394_2886_1_158 Bool.false Bool.false (cse_42 ec51394_2886_1_152 ec51394_2886_1_157 Bool.false Bool.false (cse_42 ec51394_2886_1_124 ec51394_2886_1_135 Bool.false Bool.false (cse_43 ec51394_2886_1_120 Bool.false (nat_lit 2559) (cse_40 ec51394_2886_1_52 ec51394_2886_1_6 ec51394_2886_1_67 ec51394_2886_1_94 cse_68 cse_58 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))) (cse_43 ec51394_2886_1_134 Bool.false (nat_lit 383) (cse_40 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) ec51394_2886_1_12) ec51394_2886_1_7 ec51394_2886_1_112 ec51394_2886_1_95 (cse_45 ec51394_2886_1_12 ec51394_2886_1_108 (nat_lit 8) (cse_36 ec51394_2886_1_58 ec51394_2886_1_12 cse_33 cse_37)) (cse_38 ec51394_2886_1_55 ec51394_2886_1_7 cse_29 cse_55) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 390625) (nat_lit 8) (nat_lit 5) ((by decide +kernel)))))) (cse_42 ec51394_2886_1_150 ec51394_2886_1_137 Bool.false Bool.false (cse_43 ec51394_2886_1_149 Bool.false (nat_lit 127) (cse_48 ec51394_2886_1_5 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec51394_2886_1_24 ec51394_2886_1_12) ec51394_2886_1_100 ec51394_2886_1_133 (cse_36 ec51394_2886_1_56 ec51394_2886_1_5 cse_31 cse_54) (cse_41 ec51394_2886_1_24 ec51394_2886_1_12 ec51394_2886_1_98 ec51394_2886_1_109 (cse_51 (nat_lit 1) cse_58) cse_53) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 10) (nat_lit 1) (nat_lit 2) (nat_lit 5) ((by decide +kernel)) ((by decide +kernel))))) (cse_43 ec51394_2886_1_136 Bool.false (nat_lit 127) (cse_48 ec51394_2886_1_10 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec51394_2886_1_12) ec51394_2886_1_103 ec51394_2886_1_111 (cse_36 ec51394_2886_1_57 ec51394_2886_1_10 cse_32 cse_52) (cse_50 (nat_lit 3) cse_53) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 125) (nat_lit 3) (nat_lit 5) ((by decide +kernel))))))) (cse_42 ec51394_2886_1_151 ec51394_2886_1_154 Bool.false Bool.false (cse_42 ec51394_2886_1_128 ec51394_2886_1_118 Bool.false Bool.false (cse_43 ec51394_2886_1_127 Bool.false (nat_lit 9) (cse_46 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec51394_2886_1_52) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec51394_2886_1_12) ec51394_2886_1_72 ec51394_2886_1_110 (cse_45 ec51394_2886_1_52 ec51394_2886_1_67 (nat_lit 594) cse_68) (cse_50 (nat_lit 256) cse_53) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1)) (cse_43 ec51394_2886_1_116 Bool.false (nat_lit 383) (cse_46 ec51394_2886_1_75 cse_5 ec51394_2886_1_80 ec51394_2886_1_78 (cse_36 ec51394_2886_1_33 ec51394_2886_1_75 cse_17 cse_63) cse_66 (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec51394_2886_1_69 cse_2 h ec51394_2886_1_163)))) (cse_42 ec51394_2886_1_142 ec51394_2886_1_140 Bool.false Bool.false (cse_43 ec51394_2886_1_141 Bool.false (nat_lit 127) (cse_48 cse_7 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_5 ec51394_2886_1_9) ec51394_2886_1_85 ec51394_2886_1_123 (cse_36 ec51394_2886_1_44 cse_7 cse_24 cse_61) (cse_41 cse_5 ec51394_2886_1_9 ec51394_2886_1_78 ec51394_2886_1_90 cse_66 (cse_38 ec51394_2886_1_49 ec51394_2886_1_9 cse_27 cse_57)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false cse_3 cse_1 Bool.false (nat_lit 1000) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec51394_2886_1_51 cse_1 Bool.false (nat_lit 1000) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000))) ((by decide +kernel))).1 cse_10))) (cse_43 ec51394_2886_1_139 Bool.false (nat_lit 127) (cse_40 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_8 ec51394_2886_1_8) cse_9 ec51394_2886_1_119 ec51394_2886_1_82 (cse_44 cse_8 ec51394_2886_1_8 ec51394_2886_1_74 ec51394_2886_1_88 (cse_36 ec51394_2886_1_17 cse_8 ec51394_2886_1_73 cse_65) (cse_36 ec51394_2886_1_46 ec51394_2886_1_8 cse_26 cse_59)) (cse_38 ec51394_2886_1_39 cse_9 cse_23 cse_62) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false cse_6 cse_4 Bool.false (nat_lit 1) (nat_lit 10) cse_15 ((by decide +kernel))).1 cse_16))))))) ((by decide +kernel)))

omit h in
theorem _root_.ec51394_3226_1_71 :
    ∀ (k n d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale ec51394_3226_1_69 (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false n d → OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec51394_3226_1_69 k) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) n k) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) d k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec51394_3226_1_69

omit h in
theorem _root_.ec51394_3226_1_100 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec51394_3226_1_10 ec51394_3226_1_90 ec51394_3226_1_10 ec51394_3226_1_90 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec51394_3226_1_10 ec51394_3226_1_90

omit h in
theorem _root_.ec51394_3226_1_101 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec51394_3226_1_10 ec51394_3226_1_90 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec51394_3226_1_10 ec51394_3226_1_90) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec51394_3226_1_10 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec51394_3226_1_10 ec51394_3226_1_90

omit h in
theorem _root_.ec51394_3226_1_103 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec51394_3226_1_10 ec51394_3226_1_90 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec51394_3226_1_10 ec51394_3226_1_90) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec51394_3226_1_10 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec51394_3226_1_10 ec51394_3226_1_90

omit h in
theorem _root_.ec51394_3226_1_125 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec51394_3226_1_16 ec51394_3226_1_116 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec51394_3226_1_16 ec51394_3226_1_116) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec51394_3226_1_16 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40004) ec51394_3226_1_16 ec51394_3226_1_116

omit h in
theorem _root_.ec51394_3226_1_126 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400000004) ec51394_3226_1_15 ec51394_3226_1_115 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 400000004) ec51394_3226_1_15 ec51394_3226_1_115) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec51394_3226_1_15 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 400000004) ec51394_3226_1_15 ec51394_3226_1_115

omit h in
theorem _root_.ec51394_3226_1_128 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec51394_3226_1_16 ec51394_3226_1_116 ec51394_3226_1_16 ec51394_3226_1_116 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40004) ec51394_3226_1_16 ec51394_3226_1_116

omit h in
theorem _root_.ec51394_3226_1_130 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400000004) ec51394_3226_1_15 ec51394_3226_1_115 ec51394_3226_1_15 ec51394_3226_1_115 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 400000004) ec51394_3226_1_15 ec51394_3226_1_115

omit h in
theorem _root_.ec51394_3226_1_131 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec51394_3226_1_16 ec51394_3226_1_116 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec51394_3226_1_16 ec51394_3226_1_116) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec51394_3226_1_16 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40004) ec51394_3226_1_16 ec51394_3226_1_116

omit h in
theorem _root_.ec51394_3226_1_132 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400000004) ec51394_3226_1_15 ec51394_3226_1_115 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 400000004) ec51394_3226_1_15 ec51394_3226_1_115) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec51394_3226_1_15 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 400000004) ec51394_3226_1_15 ec51394_3226_1_115

omit h in
theorem _root_.ec51394_3226_1_136 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec51394_3226_1_92) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 100000000) ec51394_3226_1_24)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec51394_3226_1_92 ec51394_3226_1_24 Bool.false (nat_lit 100000000) (nat_lit 0) (ec51394_3226_1_71 ec51394_3226_1_12 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10)))

omit h in
theorem _root_.ec51394_3226_1_156 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec51394_3226_1_10 ec51394_3226_1_90 ec51394_3226_1_1 ec51394_3226_1_53 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec51394_3226_1_10 ec51394_3226_1_90 ec51394_3226_1_1 ec51394_3226_1_65 ec51394_3226_1_53 ec51394_3226_1_100

omit h in
theorem _root_.ec51394_3226_1_166 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec51394_3226_1_16 ec51394_3226_1_116 ec51394_3226_1_5 ec51394_3226_1_55 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40004) ec51394_3226_1_16 ec51394_3226_1_116 ec51394_3226_1_5 ec51394_3226_1_91 ec51394_3226_1_55 ec51394_3226_1_128

omit h in
theorem _root_.ec51394_3226_1_167 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400000004) ec51394_3226_1_15 ec51394_3226_1_115 ec51394_3226_1_3 ec51394_3226_1_52 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 400000004) ec51394_3226_1_15 ec51394_3226_1_115 ec51394_3226_1_3 ec51394_3226_1_92 ec51394_3226_1_52 ec51394_3226_1_130

set_option maxRecDepth 4000000 in
theorem fits {d : ℕ} (hd : d ≤ 10 * p.k) : d * step p ≤ p.B ^ 4 := by
  exact (let cse_0 := @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p;
let cse_1 := @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p;
let cse_2 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec51394_3226_1_0 d);
let cse_3 := Real.log cse_0;
let cse_4 := ec51394_3226_1_0 cse_1;
let cse_5 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_0;
let cse_6 := ec51394_3226_1_57 cse_0 ec51394_3226_1_13;
let cse_7 := ec51394_3226_1_35 ec51394_3226_1_38 cse_4;
let cse_8 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_4;
let cse_9 := ec51394_3226_1_57 cse_3 ec51394_3226_1_13;
let cse_10 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_5;
let cse_11 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_6;
let cse_12 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_7;
let cse_13 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_9;
let cse_14 := ec51394_3226_1_35 cse_9 ec51394_3226_1_73;
let cse_15 := (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false cse_0 ec51394_3226_1_13 (@Eq.refl Bool Bool.true)).2;
let cse_16 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_14;
let cse_17 := (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false cse_3 ec51394_3226_1_13 (@Eq.refl Bool Bool.true)).2;
let cse_18 := @HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) ec51394_3226_1_17 cse_1;
let cse_19 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19660401376252) (nat_lit 1) cse_8 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 19660401376252));
let cse_20 := ec51394_3226_1_0 cse_18;
let cse_21 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1) cse_14 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44));
let cse_22 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_20;
let cse_23 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19660401376252) ec51394_3226_1_7 ec51394_3226_1_24 cse_19;
let cse_24 := @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) cse_9 ec51394_3226_1_69;
let cse_25 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right cse_9 ec51394_3226_1_73 Bool.false (nat_lit 1) (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec51394_3226_1_69 Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10)));
let cse_26 := ec51394_3226_1_35 (ec51394_3226_1_0 d) cse_24;
let cse_27 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_26;
let cse_28 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) ec51394_3226_1_4 cse_9 cse_21;
let cse_29 := (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec51394_3226_1_0 d) cse_24).2.2.2.2.2.2;
let cse_30 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec51394_3226_1_14 cse_28;
let cse_31 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 44) ec51394_3226_1_14 cse_28;
let cse_32 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 44) ec51394_3226_1_14 cse_28;
let cse_33 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 44) ec51394_3226_1_14 cse_28;
let cse_34 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19660401376252) ec51394_3226_1_11 cse_22 cse_23;
let cse_35 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19660401376252) ec51394_3226_1_29 cse_12 cse_34;
let cse_36 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19660401376252) ec51394_3226_1_39 ec51394_3226_1_92 cse_35;
let cse_37 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19660401376252) ec51394_3226_1_56 cse_5 cse_36;
let cse_38 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19660401376252) ec51394_3226_1_61 cse_11 cse_37;
let cse_39 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 44) ec51394_3226_1_14 cse_28 ec51394_3226_1_4 cse_9 cse_21 cse_31;
let cse_40 := OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_3226_1_92 cse_5 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 400000004) ec51394_3226_1_15 ec51394_3226_1_115 (Nat.add ec51394_3226_1_59 ec51394_3226_1_70) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_3226_1_92 (nat_lit 0) (ec51394_3226_1_26 ec51394_3226_1_3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec51394_3226_1_129) (ec51394_3226_1_132 ec51394_3226_1_3 ec51394_3226_1_92 ec51394_3226_1_52 ec51394_3226_1_130) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec51394_3226_1_129 ec51394_3226_1_59 ec51394_3226_1_70 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec51394_3226_1_129 ec51394_3226_1_42 Bool.true (nat_lit 99999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec51394_3226_1_129 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_3226_1_24 (nat_lit 0) ec51394_3226_1_31 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec51394_3226_1_129) (ec51394_3226_1_126 (nat_lit 1) ec51394_3226_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 400000004)) ec51394_3226_1_167) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec51394_3226_1_129 ec51394_3226_1_36 ec51394_3226_1_92 ec51394_3226_1_50 ec51394_3226_1_51 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec51394_3226_1_129 ec51394_3226_1_24 ec51394_3226_1_28 (nat_lit 100000000) (ec51394_3226_1_132 (nat_lit 1) ec51394_3226_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 400000004)) ec51394_3226_1_167)) (ec51394_3226_1_126 ec51394_3226_1_3 ec51394_3226_1_92 ec51394_3226_1_52 ec51394_3226_1_130) ec51394_3226_1_136))) h;
let cse_41 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19660401376252) ec51394_3226_1_62 cse_27 cse_38;
let cse_42 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19660401376252) ec51394_3226_1_63 cse_2 cse_41;
let cse_43 := OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_3226_1_65 cse_4 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec51394_3226_1_10 ec51394_3226_1_90 (Nat.add ec51394_3226_1_58 ec51394_3226_1_68) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_3226_1_65 (nat_lit 0) (ec51394_3226_1_20 ec51394_3226_1_1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec51394_3226_1_102) (ec51394_3226_1_101 ec51394_3226_1_1 ec51394_3226_1_65 ec51394_3226_1_53 ec51394_3226_1_100) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec51394_3226_1_102 ec51394_3226_1_58 ec51394_3226_1_68 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec51394_3226_1_102 ec51394_3226_1_46 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec51394_3226_1_102 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_3226_1_24 (nat_lit 0) ec51394_3226_1_32 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec51394_3226_1_102) (ec51394_3226_1_103 (nat_lit 1) ec51394_3226_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec51394_3226_1_156) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec51394_3226_1_102 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec51394_3226_1_24) ec51394_3226_1_65 ec51394_3226_1_43 ec51394_3226_1_48 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec51394_3226_1_102 ec51394_3226_1_24 ec51394_3226_1_27 (nat_lit 2) (ec51394_3226_1_101 (nat_lit 1) ec51394_3226_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec51394_3226_1_156)) (ec51394_3226_1_103 ec51394_3226_1_1 ec51394_3226_1_65 ec51394_3226_1_53 ec51394_3226_1_100) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec51394_3226_1_65 ec51394_3226_1_24 Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) cse_1 (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k_ge q p));
let cse_44 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19660401376252) ec51394_3226_1_66 cse_16 cse_42;
let cse_45 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19660401376252) ec51394_3226_1_72 cse_13 cse_44;
let cse_46 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19660401376252) ec51394_3226_1_74 ec51394_3226_1_9 cse_45;
let cse_47 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19660401376252) ec51394_3226_1_75 cse_10 cse_46;
let cse_48 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19660401376252) ec51394_3226_1_76 ec51394_3226_1_8 cse_47;
let cse_49 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 19660401376252) ec51394_3226_1_77 cse_48;
let cse_50 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 19660401376252) ec51394_3226_1_77 cse_48;
let cse_51 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 19660401376252) ec51394_3226_1_77 cse_48;
let cse_52 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 19660401376252) ec51394_3226_1_77 cse_48;
let cse_53 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19660401376252) ec51394_3226_1_77 cse_48;
let cse_54 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP cse_53;
let cse_55 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT cse_53;
let cse_56 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP cse_53;
let cse_57 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE cse_53;
let cse_58 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM cse_53;
let cse_59 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev cse_53;
let cse_60 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq cse_53;
let cse_61 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_53;
let cse_62 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul cse_53;
let cse_63 := cse_50 ec51394_3226_1_76 ec51394_3226_1_8 cse_47 cse_51;
let cse_64 := cse_50 ec51394_3226_1_75 cse_10 cse_46 cse_63;
let cse_65 := cse_50 ec51394_3226_1_74 ec51394_3226_1_9 cse_45 cse_64;
let cse_66 := cse_50 ec51394_3226_1_72 cse_13 cse_44 cse_65;
let cse_67 := cse_50 ec51394_3226_1_66 cse_16 cse_42 cse_66;
let cse_68 := cse_50 ec51394_3226_1_63 cse_2 cse_41 cse_67;
let cse_69 := cse_50 ec51394_3226_1_62 cse_27 cse_38 cse_68;
let cse_70 := cse_50 ec51394_3226_1_61 cse_11 cse_37 cse_69;
let cse_71 := cse_50 ec51394_3226_1_56 cse_5 cse_36 cse_70;
let cse_72 := cse_52 ec51394_3226_1_56 cse_5 cse_36 cse_70;
let cse_73 := cse_50 ec51394_3226_1_39 ec51394_3226_1_92 cse_35 cse_71;
let cse_74 := cse_50 ec51394_3226_1_29 cse_12 cse_34 cse_73;
let cse_75 := cse_50 ec51394_3226_1_11 cse_22 cse_23 cse_74;
let cse_76 := cse_50 ec51394_3226_1_7 ec51394_3226_1_24 cse_19 cse_75;
let cse_77 := cse_52 ec51394_3226_1_7 ec51394_3226_1_24 cse_19 cse_75;
@Classical.byContradiction (@LE.le Real Real.instLE cse_26 cse_6) fun (h_1 : Not (@LE.le Real Real.instLE cse_26 cse_6)) ↦
  let cse_0_1 := OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe cse_26 cse_6 h_1;
  let cse_1_1 := OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_6 cse_26 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules cse_0 ec51394_3226_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 2))).1 cse_0_1;
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 19660401376252) ec51394_3226_1_77 cse_48 (Nat.add ec51394_3226_1_176 ec51394_3226_1_177) (cse_61 ec51394_3226_1_176 ec51394_3226_1_177 Bool.true Bool.true (cse_61 ec51394_3226_1_168 ec51394_3226_1_173 Bool.true Bool.false (cse_61 ec51394_3226_1_138 ec51394_3226_1_157 Bool.false Bool.true (cse_62 ec51394_3226_1_134 Bool.false (nat_lit 16383) (cse_57 cse_8 cse_5 ec51394_3226_1_81 ec51394_3226_1_99 (cse_49 (nat_lit 1) cse_8 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 19660401376252)) cse_76) cse_72 (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false cse_4 cse_0 (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k_le q p) cse_43))) (cse_61 ec51394_3226_1_95 ec51394_3226_1_143 Bool.true Bool.false (cse_62 ec51394_3226_1_85 Bool.true (nat_lit 4915098951423) (cse_55 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_3226_1_24 (nat_lit 0) ec51394_3226_1_83 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM cse_53) cse_77 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (cse_62 ec51394_3226_1_141 Bool.false (nat_lit 49150) (cse_57 ec51394_3226_1_92 cse_5 ec51394_3226_1_97 ec51394_3226_1_99 (cse_49 ec51394_3226_1_39 ec51394_3226_1_92 cse_35 cse_71) cse_72 h)))) (cse_61 ec51394_3226_1_164 ec51394_3226_1_169 Bool.false Bool.false (cse_61 ec51394_3226_1_140 ec51394_3226_1_137 Bool.false Bool.false (cse_62 ec51394_3226_1_135 Bool.false (nat_lit 49150) (cse_59 ec51394_3226_1_36 ec51394_3226_1_92 ec51394_3226_1_86 ec51394_3226_1_96 (cse_58 ec51394_3226_1_24 ec51394_3226_1_84 (nat_lit 100000000) (cse_49 ec51394_3226_1_7 ec51394_3226_1_24 cse_19 cse_75)) (cse_52 ec51394_3226_1_39 ec51394_3226_1_92 cse_35 cse_71) ec51394_3226_1_136)) (cse_62 ec51394_3226_1_133 Bool.false (nat_lit 16383) (cse_60 cse_22 cse_12 ec51394_3226_1_87 ec51394_3226_1_93 (cse_49 ec51394_3226_1_11 cse_22 cse_23 cse_74) (cse_52 ec51394_3226_1_29 cse_12 cse_34 cse_73) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false cse_20 cse_7 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul ec51394_3226_1_17 cse_1))))) (cse_61 ec51394_3226_1_148 ec51394_3226_1_154 Bool.false Bool.false (cse_62 ec51394_3226_1_145 Bool.false (nat_lit 16383) (cse_59 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) cse_5) cse_11 ec51394_3226_1_105 ec51394_3226_1_104 (cse_58 cse_5 ec51394_3226_1_98 (nat_lit 4) (cse_49 ec51394_3226_1_56 cse_5 cse_36 cse_70)) (cse_52 ec51394_3226_1_61 cse_11 cse_37 cse_69) cse_15.2.1)) (cse_62 ec51394_3226_1_152 Bool.false (nat_lit 16383) (cse_60 cse_13 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) cse_10) ec51394_3226_1_114 ec51394_3226_1_122 (cse_49 ec51394_3226_1_72 cse_13 cse_44 cse_65) (cse_56 cse_10 ec51394_3226_1_119 (nat_lit 4) (cse_52 ec51394_3226_1_75 cse_10 cse_46 cse_63)) cse_17.2.1))))) (cse_61 ec51394_3226_1_174 ec51394_3226_1_175 Bool.true Bool.true (cse_61 ec51394_3226_1_155 ec51394_3226_1_172 Bool.false Bool.true (cse_62 ec51394_3226_1_153 Bool.false (nat_lit 16383) (cse_60 ec51394_3226_1_9 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec51394_3226_1_8) ec51394_3226_1_117 ec51394_3226_1_123 (cse_49 ec51394_3226_1_74 ec51394_3226_1_9 cse_45 cse_64) (cse_49 ec51394_3226_1_76 ec51394_3226_1_8 cse_47 cse_51) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kinv Bool.false (nat_lit 10)))) (cse_61 ec51394_3226_1_162 ec51394_3226_1_160 Bool.false Bool.true (cse_62 ec51394_3226_1_161 Bool.false (nat_lit 16383) (cse_60 cse_27 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_2 cse_16) ec51394_3226_1_108 ec51394_3226_1_150 (cse_49 ec51394_3226_1_62 cse_27 cse_38 cse_68) (cse_54 cse_2 cse_16 ec51394_3226_1_110 ec51394_3226_1_112 (cse_52 ec51394_3226_1_63 cse_2 cse_41 cse_67) (cse_52 ec51394_3226_1_66 cse_16 cse_42 cse_66)) (cse_29.2.2.2.2.1 cse_1_1))) (cse_55 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) cse_10) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_5 ec51394_3226_1_37) ec51394_3226_1_121 ec51394_3226_1_139 (cse_58 cse_10 ec51394_3226_1_120 (nat_lit 65536) (cse_49 ec51394_3226_1_75 cse_10 cse_46 cse_63)) (cse_54 cse_5 ec51394_3226_1_37 ec51394_3226_1_99 ec51394_3226_1_89 cse_72 (cse_56 ec51394_3226_1_24 ec51394_3226_1_83 (nat_lit 1048576) cse_77)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false cse_5).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_5 cse_40))))) (cse_61 ec51394_3226_1_170 ec51394_3226_1_171 Bool.false Bool.true (cse_61 ec51394_3226_1_159 ec51394_3226_1_144 Bool.false Bool.false (cse_62 ec51394_3226_1_158 Bool.false (nat_lit 16383) (cse_60 cse_12 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_8 ec51394_3226_1_8) ec51394_3226_1_94 ec51394_3226_1_147 (cse_49 ec51394_3226_1_29 cse_12 cse_34 cse_73) (cse_54 cse_8 ec51394_3226_1_8 ec51394_3226_1_80 ec51394_3226_1_124 (cse_52 (nat_lit 1) cse_8 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 19660401376252)) cse_76) (cse_52 ec51394_3226_1_76 ec51394_3226_1_8 cse_47 cse_51)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false cse_7 cse_4 Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec51394_3226_1_38 cse_4 Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec51394_3226_1_17)) (@Eq.refl Bool Bool.true)).1 cse_43))) (cse_62 ec51394_3226_1_142 Bool.false (nat_lit 16383) (cse_57 cse_2 cse_22 ec51394_3226_1_109 ec51394_3226_1_88 (cse_49 ec51394_3226_1_63 cse_2 cse_41 cse_67) (cse_52 ec51394_3226_1_11 cse_22 cse_23 cse_74) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec51394_3226_1_0 d) cse_20 (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe d cse_18 hd) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec51394_3226_1_0 d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec51394_3226_1_0 d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) cse_26 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec51394_3226_1_0 d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_14) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le cse_26 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) cse_29.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 44) ec51394_3226_1_14 cse_28 (Nat.add ec51394_3226_1_54 ec51394_3226_1_67) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_14 (nat_lit 0) (ec51394_3226_1_25 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP cse_30) (cse_32 (nat_lit 1) cse_14 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) cse_39) (nat_lit 9) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_30 ec51394_3226_1_54 ec51394_3226_1_67 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE cse_30 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_9 (nat_lit 0) ec51394_3226_1_44 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM cse_30) (cse_33 ec51394_3226_1_4 cse_9 cse_21 cse_31) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules cse_3 ec51394_3226_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 2))).1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev cse_30 cse_9 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) cse_14) ec51394_3226_1_40 ec51394_3226_1_47 (cse_32 ec51394_3226_1_4 cse_9 cse_21 cse_31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP cse_30 cse_14 ec51394_3226_1_34 (nat_lit 10) (cse_33 (nat_lit 1) cse_14 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) cse_39)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear cse_14 cse_9 Bool.false (nat_lit 1) (nat_lit 9) cse_25))))) cse_1_1)))))) (cse_61 ec51394_3226_1_149 ec51394_3226_1_165 Bool.true Bool.false (cse_62 ec51394_3226_1_146 Bool.true (nat_lit 16383) (cse_55 cse_11 cse_27 ec51394_3226_1_106 ec51394_3226_1_107 (cse_49 ec51394_3226_1_61 cse_11 cse_37 cse_69) (cse_52 ec51394_3226_1_62 cse_27 cse_38 cse_68) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false cse_6 cse_26 cse_0_1 (cse_15.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_3226_1_91 cse_0 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40004) ec51394_3226_1_16 ec51394_3226_1_116 (Nat.add ec51394_3226_1_60 ec51394_3226_1_64) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_3226_1_91 (nat_lit 0) (ec51394_3226_1_23 ec51394_3226_1_5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec51394_3226_1_127) (ec51394_3226_1_131 ec51394_3226_1_5 ec51394_3226_1_91 ec51394_3226_1_55 ec51394_3226_1_128) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec51394_3226_1_127 ec51394_3226_1_60 ec51394_3226_1_64 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec51394_3226_1_127 ec51394_3226_1_49 Bool.true (nat_lit 9999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec51394_3226_1_127 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_3226_1_24 (nat_lit 0) ec51394_3226_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec51394_3226_1_127) (ec51394_3226_1_125 (nat_lit 1) ec51394_3226_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec51394_3226_1_166) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec51394_3226_1_127 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) ec51394_3226_1_24) ec51394_3226_1_91 ec51394_3226_1_41 ec51394_3226_1_45 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec51394_3226_1_127 ec51394_3226_1_24 ec51394_3226_1_33 (nat_lit 10000) (ec51394_3226_1_131 (nat_lit 1) ec51394_3226_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec51394_3226_1_166)) (ec51394_3226_1_125 ec51394_3226_1_5 ec51394_3226_1_91 ec51394_3226_1_55 ec51394_3226_1_128) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec51394_3226_1_91 ec51394_3226_1_24 Bool.false (nat_lit 10000) (nat_lit 0) (ec51394_3226_1_71 ec51394_3226_1_13 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B_ge q p)))))) (cse_62 ec51394_3226_1_163 Bool.false (nat_lit 16383) (cse_60 cse_16 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_13 ec51394_3226_1_9) ec51394_3226_1_111 ec51394_3226_1_151 (cse_49 ec51394_3226_1_66 cse_16 cse_42 cse_66) (cse_54 cse_13 ec51394_3226_1_9 ec51394_3226_1_113 ec51394_3226_1_118 (cse_52 ec51394_3226_1_72 cse_13 cse_44 cse_65) (cse_52 ec51394_3226_1_74 ec51394_3226_1_9 cse_45 cse_64)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false cse_14 cse_9 Bool.false (nat_lit 1) (nat_lit 10) cse_25 (@Eq.refl Bool Bool.true)).1 (cse_17.1 cse_40)))))))) (@Eq.refl Bool Bool.true))

end Room

variable (p)

theorem allowance_nonneg (d : ℕ) : 0 ≤ allowance p d :=
  mul_nonneg (Nat.cast_nonneg _) (step_nonneg _)

theorem allowance_succ (d : ℕ) : allowance p (d + 1) = allowance p d + step p := by
  simp [allowance, add_mul]

end

open Birth

variable {q : ℕ} {p : Params q} {K : Type} [Field K]
variable {n : ℕ} {E : Type} {S T : State}

/-! ### Split rules on vectors -/

theorem _root_.ec51394_7750_1_72 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec51394_7750_1_35) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 3) ec51394_7750_1_21)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec51394_7750_1_35 ec51394_7750_1_21 Bool.false (nat_lit 3) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec51394_7750_1_19)

theorem _root_.ec51394_7750_1_79 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec51394_7750_1_64 ec51394_7750_1_17) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec51394_7750_1_17) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec51394_7750_1_17) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec51394_7750_1_64 ec51394_7750_1_17 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

theorem _root_.ec51394_7750_1_82 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec51394_7750_1_18 ec51394_7750_1_73 ec51394_7750_1_18 ec51394_7750_1_73 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16) ec51394_7750_1_18 ec51394_7750_1_73

theorem _root_.ec51394_7750_1_85 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec51394_7750_1_18 ec51394_7750_1_73 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec51394_7750_1_18 ec51394_7750_1_73) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec51394_7750_1_18 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16) ec51394_7750_1_18 ec51394_7750_1_73

theorem _root_.ec51394_7750_1_86 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec51394_7750_1_18 ec51394_7750_1_73 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec51394_7750_1_18 ec51394_7750_1_73) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec51394_7750_1_18 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16) ec51394_7750_1_18 ec51394_7750_1_73

theorem _root_.ec51394_7750_1_89 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_7750_1_87 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec51394_7750_1_87

theorem _root_.ec51394_7750_1_90 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec51394_7750_1_87 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec51394_7750_1_87 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec51394_7750_1_87 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec51394_7750_1_87

theorem _root_.ec51394_7750_1_127 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec51394_7750_1_15 ec51394_7750_1_122 ec51394_7750_1_15 ec51394_7750_1_122 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40004) ec51394_7750_1_15 ec51394_7750_1_122

theorem _root_.ec51394_7750_1_128 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec51394_7750_1_15 ec51394_7750_1_122 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec51394_7750_1_15 ec51394_7750_1_122) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec51394_7750_1_15 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40004) ec51394_7750_1_15 ec51394_7750_1_122

theorem _root_.ec51394_7750_1_129 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec51394_7750_1_15 ec51394_7750_1_122 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec51394_7750_1_15 ec51394_7750_1_122) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec51394_7750_1_15 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40004) ec51394_7750_1_15 ec51394_7750_1_122

theorem _root_.ec51394_7750_1_142 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec51394_7750_1_18 ec51394_7750_1_73 ec51394_7750_1_3 ec51394_7750_1_51 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16) ec51394_7750_1_18 ec51394_7750_1_73 ec51394_7750_1_3 ec51394_7750_1_35 ec51394_7750_1_51 ec51394_7750_1_82

theorem _root_.ec51394_7750_1_143 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec51394_7750_1_18 ec51394_7750_1_73) ec51394_7750_1_35 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec51394_7750_1_18 ec51394_7750_1_3) :=
  ec51394_7750_1_86 ec51394_7750_1_3 ec51394_7750_1_35 ec51394_7750_1_51 ec51394_7750_1_82

theorem _root_.ec51394_7750_1_144 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec51394_7750_1_18 ec51394_7750_1_73) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec51394_7750_1_35) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec51394_7750_1_18 ec51394_7750_1_3) :=
  ec51394_7750_1_85 ec51394_7750_1_3 ec51394_7750_1_35 ec51394_7750_1_51 ec51394_7750_1_82

theorem _root_.ec51394_7750_1_163 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec51394_7750_1_15 ec51394_7750_1_122 ec51394_7750_1_0 ec51394_7750_1_49 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40004) ec51394_7750_1_15 ec51394_7750_1_122 ec51394_7750_1_0 ec51394_7750_1_100 ec51394_7750_1_49 ec51394_7750_1_127

theorem _root_.ec51394_7750_1_164 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_7750_1_87 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec51394_7750_1_21)) (Nat.mul (nat_lit 3) ec51394_7750_1_31) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec51394_7750_1_87 ec51394_7750_1_21 ec51394_7750_1_31 (nat_lit 3) (ec51394_7750_1_85 (nat_lit 1) ec51394_7750_1_21 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) ec51394_7750_1_142)

theorem _root_.ec51394_7750_1_169 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec51394_7750_1_87 (Nat.mul (Nat.succ (nat_lit 2)) ec51394_7750_1_40) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec51394_7750_1_87 ec51394_7750_1_40 Bool.true (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec51394_7750_1_87 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_7750_1_21 (nat_lit 0) ec51394_7750_1_29 ec51394_7750_1_89 (ec51394_7750_1_86 (nat_lit 1) ec51394_7750_1_21 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) ec51394_7750_1_142) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)

theorem _root_.ec51394_7750_1_175 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_7750_1_100 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40004) ec51394_7750_1_15 ec51394_7750_1_122 (Nat.add ec51394_7750_1_54 ec51394_7750_1_66) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_7750_1_100 (nat_lit 0) (ec51394_7750_1_22 ec51394_7750_1_0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec51394_7750_1_126) (ec51394_7750_1_128 ec51394_7750_1_0 ec51394_7750_1_100 ec51394_7750_1_49 ec51394_7750_1_127) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec51394_7750_1_126 ec51394_7750_1_54 ec51394_7750_1_66 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec51394_7750_1_126 ec51394_7750_1_36 Bool.true (nat_lit 9999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec51394_7750_1_126 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_7750_1_21 (nat_lit 0) ec51394_7750_1_27 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec51394_7750_1_126) (ec51394_7750_1_129 (nat_lit 1) ec51394_7750_1_21 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec51394_7750_1_163) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec51394_7750_1_126 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) ec51394_7750_1_21) ec51394_7750_1_100 ec51394_7750_1_39 ec51394_7750_1_41 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec51394_7750_1_126 ec51394_7750_1_21 ec51394_7750_1_26 (nat_lit 10000) (ec51394_7750_1_128 (nat_lit 1) ec51394_7750_1_21 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec51394_7750_1_163)) (ec51394_7750_1_129 ec51394_7750_1_0 ec51394_7750_1_100 ec51394_7750_1_49 ec51394_7750_1_127) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec51394_7750_1_100 ec51394_7750_1_21 Bool.false (nat_lit 10000) (nat_lit 0) ec51394_7750_1_79)))

theorem _root_.ec51394_8020_1_51 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec51394_8020_1_34 ec51394_8020_1_11) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec51394_8020_1_11) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec51394_8020_1_11) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec51394_8020_1_34 ec51394_8020_1_11 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

theorem _root_.ec51394_8020_1_77 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec51394_8020_1_12 ec51394_8020_1_73 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec51394_8020_1_12 ec51394_8020_1_73) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec51394_8020_1_12 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40004) ec51394_8020_1_12 ec51394_8020_1_73

theorem _root_.ec51394_8020_1_78 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec51394_8020_1_12 ec51394_8020_1_73 ec51394_8020_1_12 ec51394_8020_1_73 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40004) ec51394_8020_1_12 ec51394_8020_1_73

theorem _root_.ec51394_8020_1_79 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec51394_8020_1_12 ec51394_8020_1_73 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec51394_8020_1_12 ec51394_8020_1_73) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec51394_8020_1_12 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40004) ec51394_8020_1_12 ec51394_8020_1_73

theorem _root_.ec51394_8020_1_105 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec51394_8020_1_12 ec51394_8020_1_73 ec51394_8020_1_2 ec51394_8020_1_25 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40004) ec51394_8020_1_12 ec51394_8020_1_73 ec51394_8020_1_2 ec51394_8020_1_61 ec51394_8020_1_25 ec51394_8020_1_78

theorem _root_.ec51394_8020_1_111 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_8020_1_61 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40004) ec51394_8020_1_12 ec51394_8020_1_73 (Nat.add ec51394_8020_1_28 ec51394_8020_1_33) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_8020_1_61 (nat_lit 0) (ec51394_8020_1_15 ec51394_8020_1_2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec51394_8020_1_76) (ec51394_8020_1_77 ec51394_8020_1_2 ec51394_8020_1_61 ec51394_8020_1_25 ec51394_8020_1_78) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec51394_8020_1_76 ec51394_8020_1_28 ec51394_8020_1_33 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec51394_8020_1_76 ec51394_8020_1_20 Bool.true (nat_lit 9999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec51394_8020_1_76 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_8020_1_16 (nat_lit 0) ec51394_8020_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec51394_8020_1_76) (ec51394_8020_1_79 (nat_lit 1) ec51394_8020_1_16 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec51394_8020_1_105) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec51394_8020_1_76 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) ec51394_8020_1_16) ec51394_8020_1_61 ec51394_8020_1_21 ec51394_8020_1_22 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec51394_8020_1_76 ec51394_8020_1_16 ec51394_8020_1_18 (nat_lit 10000) (ec51394_8020_1_77 (nat_lit 1) ec51394_8020_1_16 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec51394_8020_1_105)) (ec51394_8020_1_79 ec51394_8020_1_2 ec51394_8020_1_61 ec51394_8020_1_25 ec51394_8020_1_78) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec51394_8020_1_61 ec51394_8020_1_16 Bool.false (nat_lit 10000) (nat_lit 0) ec51394_8020_1_51)))

set_option maxRecDepth 4000000 in
theorem toolkit_q846_oai [NumberField K] (hr : Room p)
    (hf : Fan.Splitting K p.W) (hg : Fan.Splitting K p.B) :
    ∃ W : Walls p, Toolkit K W := by
  have hc : p.count ≤ p.W := by exact (by rename_i ec_h0 ec_h1; exact (let cse_0 := @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p;
let cse_1 := @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B_ge q p;
let cse_2 := @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.count q p;
let cse_3 := ec51394_7750_1_7 cse_2;
let cse_4 := ec51394_7750_1_53 cse_0;
let cse_5 := cse_4 ec51394_7750_1_13;
let cse_6 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_0;
let cse_7 := cse_4 ec51394_7750_1_12;
let cse_8 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true cse_0;
let cse_9 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_3;
let cse_10 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_5;
let cse_11 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_7;
let cse_12 := @Fintype.card (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.Bin q p) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instFintypeBin q p);
let cse_13 := ec51394_7750_1_7 cse_12;
let cse_14 := (cse_8 ec51394_7750_1_12 (@Eq.refl Bool Bool.true)).2;
let cse_15 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_13;
let cse_16 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45697584) ec51394_7750_1_30 cse_10 ec51394_7750_1_116;
let cse_17 := @HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) cse_2 ec51394_7750_1_19;
let cse_18 := ec51394_7750_1_7 cse_17;
let cse_19 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_18;
let cse_20 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) cse_18 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12));
let cse_21 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45697584) ec51394_7750_1_37 cse_6 cse_16;
let cse_22 := OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natEq cse_12 cse_17 (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.card_bin q p);
let cse_23 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec51394_7750_1_2 cse_3 cse_20;
let cse_24 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec51394_7750_1_14 ec51394_7750_1_35 cse_23;
let cse_25 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45697584) ec51394_7750_1_52 cse_11 cse_21;
let cse_26 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec51394_7750_1_28 cse_24;
let cse_27 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec51394_7750_1_28 cse_24;
let cse_28 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec51394_7750_1_28 cse_24;
let cse_29 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec51394_7750_1_28 cse_24;
let cse_30 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec51394_7750_1_28 cse_24;
let cse_31 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_26;
let cse_32 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP cse_26;
let cse_33 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM cse_26;
let cse_34 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE cse_26;
let cse_35 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45697584) ec51394_7750_1_58 ec51394_7750_1_103 cse_25;
let cse_36 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45697584) ec51394_7750_1_61 cse_15 cse_35;
let cse_37 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45697584) ec51394_7750_1_63 cse_19 cse_36;
let cse_38 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45697584) ec51394_7750_1_67 cse_9 cse_37;
let cse_39 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45697584) ec51394_7750_1_69 ec51394_7750_1_10 cse_38;
let cse_40 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45697584) ec51394_7750_1_71 ec51394_7750_1_9 cse_39;
let cse_41 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45697584) ec51394_7750_1_75 ec51394_7750_1_8 cse_40;
let cse_42 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 45697584) ec51394_7750_1_76 cse_41;
let cse_43 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 45697584) ec51394_7750_1_76 cse_41;
let cse_44 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 45697584) ec51394_7750_1_76 cse_41;
let cse_45 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 45697584) ec51394_7750_1_76 cse_41;
let cse_46 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45697584) ec51394_7750_1_76 cse_41;
let cse_47 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP cse_46;
let cse_48 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM cse_46;
let cse_49 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_46;
let cse_50 := cse_27 ec51394_7750_1_14 ec51394_7750_1_35 cse_23 cse_30;
let cse_51 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul cse_46;
let cse_52 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT cse_46;
let cse_53 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE cse_46;
let cse_54 := cse_29 ec51394_7750_1_14 ec51394_7750_1_35 cse_23 cse_30;
let cse_55 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev cse_46;
let cse_56 := cse_27 ec51394_7750_1_2 cse_3 cse_20 cse_54;
let cse_57 := cse_29 ec51394_7750_1_2 cse_3 cse_20 cse_54;
let cse_58 := cse_28 (nat_lit 1) cse_18 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) cse_57;
let cse_59 := cse_42 ec51394_7750_1_75 ec51394_7750_1_8 cse_40 cse_43;
let cse_60 := cse_42 ec51394_7750_1_71 ec51394_7750_1_9 cse_39 cse_59;
let cse_61 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev cse_26 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_3 ec51394_7750_1_35) cse_18 ec51394_7750_1_74 ec51394_7750_1_38 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM cse_26 cse_3 ec51394_7750_1_35 ec51394_7750_1_47 ec51394_7750_1_56 (cse_28 ec51394_7750_1_2 cse_3 cse_20 cse_54) (cse_28 ec51394_7750_1_14 ec51394_7750_1_35 cse_23 cse_30)) (cse_27 (nat_lit 1) cse_18 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) cse_57) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add cse_2 ec51394_7750_1_19);
let cse_62 := cse_42 ec51394_7750_1_69 ec51394_7750_1_10 cse_38 cse_60;
let cse_63 := cse_42 ec51394_7750_1_67 cse_9 cse_37 cse_62;
let cse_64 := cse_42 ec51394_7750_1_63 cse_19 cse_36 cse_63;
let cse_65 := cse_42 ec51394_7750_1_61 cse_15 cse_35 cse_64;
let cse_66 := cse_42 ec51394_7750_1_58 ec51394_7750_1_103 cse_25 cse_65;
let cse_67 := cse_42 ec51394_7750_1_52 cse_11 cse_21 cse_66;
let cse_68 := cse_42 ec51394_7750_1_37 cse_6 cse_16 cse_67;
let cse_69 := cse_44 ec51394_7750_1_37 cse_6 cse_16 cse_67;
let cse_70 := cse_42 ec51394_7750_1_30 cse_10 ec51394_7750_1_116 cse_68;
let cse_71 := cse_42 ec51394_7750_1_16 ec51394_7750_1_70 ec51394_7750_1_68 cse_70;
let cse_72 := cse_45 ec51394_7750_1_16 ec51394_7750_1_70 ec51394_7750_1_68 cse_70;
let cse_73 := cse_42 ec51394_7750_1_4 ec51394_7750_1_11 ec51394_7750_1_50 cse_71;
@Classical.byContradiction (@LE.le Real Real.instLE cse_3 cse_7) fun (h : Not (@LE.le Real Real.instLE cse_3 cse_7)) ↦
  let cse_0_1 := OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe cse_3 cse_7 h;
  let cse_1_1 := OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_7 cse_3 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules cse_0 ec51394_7750_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 2500))).1 cse_0_1;
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 45697584) ec51394_7750_1_76 cse_41 (Nat.add ec51394_7750_1_173 ec51394_7750_1_174) (cse_49 ec51394_7750_1_173 ec51394_7750_1_174 Bool.true Bool.true (cse_49 ec51394_7750_1_168 ec51394_7750_1_170 Bool.true Bool.false (cse_49 ec51394_7750_1_139 ec51394_7750_1_158 Bool.false Bool.true (cse_51 ec51394_7750_1_136 Bool.false (nat_lit 63) (cse_53 cse_15 cse_10 ec51394_7750_1_110 ec51394_7750_1_99 (cse_45 ec51394_7750_1_61 cse_15 cse_35 cse_64) (cse_44 ec51394_7750_1_30 cse_10 ec51394_7750_1_116 cse_68) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true cse_13 cse_5 (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.card_bin_le q p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_18 cse_13 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec51394_7750_1_28 cse_24 (Nat.add ec51394_7750_1_59 ec51394_7750_1_120) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_18 (nat_lit 0) ec51394_7750_1_42 cse_32 cse_58 (nat_lit 0) (@Eq.refl Bool Bool.true) (cse_31 ec51394_7750_1_59 ec51394_7750_1_120 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT cse_26 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_3 (nat_lit 0) ec51394_7750_1_48 cse_33 cse_56 cse_1_1) (cse_31 ec51394_7750_1_60 ec51394_7750_1_98 Bool.false Bool.false (cse_34 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_7750_1_35 (nat_lit 0) ec51394_7750_1_57 cse_33 cse_50 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_7750_1_35 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 16) ec51394_7750_1_18 ec51394_7750_1_73 (Nat.add ec51394_7750_1_55 ec51394_7750_1_65) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_7750_1_35 (nat_lit 0) ec51394_7750_1_44 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec51394_7750_1_87) ec51394_7750_1_144 (nat_lit 0) (@Eq.refl Bool Bool.true) (ec51394_7750_1_90 ec51394_7750_1_55 ec51394_7750_1_65 Bool.true Bool.false ec51394_7750_1_169 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec51394_7750_1_87 ec51394_7750_1_34 ec51394_7750_1_35 ec51394_7750_1_45 ec51394_7750_1_43 ec51394_7750_1_164 ec51394_7750_1_143 ec51394_7750_1_72))))) cse_61))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe cse_13 cse_18 cse_22))))) (cse_49 ec51394_7750_1_95 ec51394_7750_1_153 Bool.true Bool.false (cse_51 ec51394_7750_1_83 Bool.true (nat_lit 3926149) (cse_52 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_7750_1_21 (nat_lit 0) ec51394_7750_1_80 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM cse_46) (cse_44 (nat_lit 1) ec51394_7750_1_21 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 45697584)) cse_73) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (cse_51 ec51394_7750_1_149 Bool.false (nat_lit 63) (cse_55 cse_19 cse_15 ec51394_7750_1_112 ec51394_7750_1_111 (cse_45 ec51394_7750_1_63 cse_19 cse_36 cse_63) (cse_44 ec51394_7750_1_61 cse_15 cse_35 cse_64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true cse_13 cse_18 cse_22))))) (cse_49 ec51394_7750_1_159 ec51394_7750_1_165 Bool.false Bool.false (cse_49 ec51394_7750_1_131 ec51394_7750_1_135 Bool.false Bool.false (cse_51 ec51394_7750_1_130 Bool.false (nat_lit 3926149) (cse_55 ec51394_7750_1_21 ec51394_7750_1_70 ec51394_7750_1_81 ec51394_7750_1_94 (cse_45 (nat_lit 1) ec51394_7750_1_21 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 45697584)) cse_73) (cse_44 ec51394_7750_1_16 ec51394_7750_1_70 ec51394_7750_1_68 cse_70) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec51394_7750_1_70 ec51394_7750_1_21 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo))) (cse_51 ec51394_7750_1_134 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq cse_46 cse_10 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 381) cse_6) ec51394_7750_1_97 ec51394_7750_1_104 (cse_45 ec51394_7750_1_30 cse_10 ec51394_7750_1_116 cse_68) (cse_47 cse_6 ec51394_7750_1_102 (nat_lit 381) cse_69) (cse_8 ec51394_7750_1_13 (@Eq.refl Bool Bool.true)).2.2.1))) (cse_49 ec51394_7750_1_140 ec51394_7750_1_155 Bool.false Bool.false (cse_51 ec51394_7750_1_137 Bool.false (nat_lit 63) (cse_55 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5000) cse_6) cse_11 ec51394_7750_1_106 ec51394_7750_1_105 (cse_48 cse_6 ec51394_7750_1_101 (nat_lit 5000) (cse_45 ec51394_7750_1_37 cse_6 cse_16 cse_67)) (cse_44 ec51394_7750_1_52 cse_11 cse_21 cse_66) cse_14.2.1)) (cse_51 ec51394_7750_1_152 Bool.false (nat_lit 295615) (cse_55 ec51394_7750_1_10 ec51394_7750_1_103 ec51394_7750_1_117 ec51394_7750_1_108 (cse_45 ec51394_7750_1_69 ec51394_7750_1_10 cse_38 cse_60) (cse_44 ec51394_7750_1_58 ec51394_7750_1_103 cse_25 cse_65) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec51394_7750_1_100 Bool.false (nat_lit 10000) (nat_lit 1) ec51394_7750_1_79)))))) (cse_49 ec51394_7750_1_171 ec51394_7750_1_172 Bool.false Bool.true (cse_49 ec51394_7750_1_162 ec51394_7750_1_166 Bool.false Bool.false (cse_51 ec51394_7750_1_161 Bool.false (nat_lit 295615) (cse_55 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec51394_7750_1_20 ec51394_7750_1_8) ec51394_7750_1_10 ec51394_7750_1_157 ec51394_7750_1_118 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM cse_46 ec51394_7750_1_20 ec51394_7750_1_8 ec51394_7750_1_123 ec51394_7750_1_124 (cse_48 ec51394_7750_1_9 ec51394_7750_1_119 (nat_lit 4) (cse_45 ec51394_7750_1_71 ec51394_7750_1_9 cse_39 cse_59)) (cse_45 ec51394_7750_1_75 ec51394_7750_1_8 cse_40 cse_43)) (cse_44 ec51394_7750_1_69 ec51394_7750_1_10 cse_38 cse_60) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10000) (nat_lit 4) (nat_lit 2) (nat_lit 625) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)))) (cse_49 ec51394_7750_1_148 ec51394_7750_1_150 Bool.false Bool.false (cse_51 ec51394_7750_1_145 Bool.false (nat_lit 1182463) (cse_55 ec51394_7750_1_70 ec51394_7750_1_9 ec51394_7750_1_91 ec51394_7750_1_121 cse_72 (cse_44 ec51394_7750_1_71 ec51394_7750_1_9 cse_39 cse_59) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true))) (cse_51 ec51394_7750_1_146 Bool.false (nat_lit 295615) (cse_55 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec51394_7750_1_11) ec51394_7750_1_8 ec51394_7750_1_92 ec51394_7750_1_125 (cse_48 ec51394_7750_1_11 ec51394_7750_1_84 (nat_lit 4) (cse_45 ec51394_7750_1_4 ec51394_7750_1_11 ec51394_7750_1_50 cse_71)) (cse_44 ec51394_7750_1_75 ec51394_7750_1_8 cse_40 cse_43) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 625) (nat_lit 4) (nat_lit 5) (@Eq.refl Bool Bool.true)))))) (cse_49 ec51394_7750_1_160 ec51394_7750_1_167 Bool.false Bool.true (cse_49 ec51394_7750_1_133 ec51394_7750_1_141 Bool.false Bool.false (cse_51 ec51394_7750_1_132 Bool.false (nat_lit 4618) (cse_53 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec51394_7750_1_70) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec51394_7750_1_11) ec51394_7750_1_96 ec51394_7750_1_93 (cse_48 ec51394_7750_1_70 ec51394_7750_1_91 (nat_lit 594) cse_72) (cse_47 ec51394_7750_1_11 ec51394_7750_1_88 (nat_lit 256) (cse_44 ec51394_7750_1_4 ec51394_7750_1_11 ec51394_7750_1_50 cse_71)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)).1)) (cse_51 ec51394_7750_1_138 Bool.false (nat_lit 295615) (cse_53 ec51394_7750_1_103 cse_6 ec51394_7750_1_109 ec51394_7750_1_102 (cse_45 ec51394_7750_1_58 ec51394_7750_1_103 cse_25 cse_65) cse_69 (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec51394_7750_1_100 cse_0 cse_1 ec51394_7750_1_175)))) (cse_49 ec51394_7750_1_151 ec51394_7750_1_156 Bool.true Bool.false (cse_51 ec51394_7750_1_147 Bool.true (nat_lit 63) (cse_52 cse_11 cse_9 ec51394_7750_1_107 ec51394_7750_1_114 (cse_45 ec51394_7750_1_52 cse_11 cse_21 cse_66) (cse_44 ec51394_7750_1_67 cse_9 cse_37 cse_62) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true cse_7 cse_3 cse_0_1 (cse_14.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_7750_1_100 cse_0 ec51394_7750_1_175 cse_1))))) (cse_51 ec51394_7750_1_154 Bool.false (nat_lit 63) (cse_53 cse_9 cse_19 ec51394_7750_1_115 ec51394_7750_1_113 (cse_45 ec51394_7750_1_67 cse_9 cse_37 cse_62) (cse_44 ec51394_7750_1_63 cse_19 cse_36 cse_63) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.true Bool.false Bool.false (nat_lit 0) (nat_lit 0) cse_3 cse_18 cse_1_1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12) ec51394_7750_1_28 cse_24 (Nat.add ec51394_7750_1_98 ec51394_7750_1_62) cse_3 cse_18 ec51394_7750_1_48 ec51394_7750_1_42 cse_56 cse_58 (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (cse_31 ec51394_7750_1_98 ec51394_7750_1_62 Bool.false Bool.false cse_61 (cse_34 ec51394_7750_1_46 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_7750_1_57 (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM cse_26 ec51394_7750_1_35 ec51394_7750_1_57 cse_50) cse_32 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 16) ec51394_7750_1_18 ec51394_7750_1_73 (Nat.add ec51394_7750_1_65 ec51394_7750_1_55) ec51394_7750_1_46 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_7750_1_44 (nat_lit 0) ec51394_7750_1_144 ec51394_7750_1_89 (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.true (ec51394_7750_1_90 ec51394_7750_1_65 ec51394_7750_1_55 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec51394_7750_1_87 ec51394_7750_1_34 ec51394_7750_1_35 ec51394_7750_1_45 ec51394_7750_1_43 ec51394_7750_1_164 ec51394_7750_1_143 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec51394_7750_1_35 ec51394_7750_1_34 ec51394_7750_1_72)) ec51394_7750_1_169)))))))))))) (@Eq.refl Bool Bool.true)))
  obtain ⟨wall, hwall, split⟩ := hf.split p.fan hc
  refine ⟨⟨wall, hwall⟩, hr, ?_, ?_⟩
  · intro S U n x d hx wx hd
    have hl := allowance_nonneg p d
    have hu : allowance p d ≤ p.W := (hr.fits hd).trans (by 
                                                              exact (by rename_i ec_h0 ec_h1; exact (let cse_0 := @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p;
let cse_1 := @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B_ge q p;
let cse_2 := ec51394_8020_1_27 cse_0;
let cse_3 := cse_2 ec51394_8020_1_9;
let cse_4 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_0;
let cse_5 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true cse_0;
let cse_6 := cse_2 ec51394_8020_1_11;
let cse_7 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_3;
let cse_8 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_6;
let cse_9 := (cse_5 ec51394_8020_1_9 (@Eq.refl Bool Bool.true)).2;
let cse_10 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12330512) ec51394_8020_1_29 cse_7 ec51394_8020_1_100;
let cse_11 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12330512) ec51394_8020_1_30 cse_4 cse_10;
let cse_12 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12330512) ec51394_8020_1_31 cse_8 cse_11;
let cse_13 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12330512) ec51394_8020_1_32 ec51394_8020_1_64 cse_12;
let cse_14 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12330512) ec51394_8020_1_37 cse_13;
let cse_15 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12330512) ec51394_8020_1_37 cse_13;
let cse_16 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12330512) ec51394_8020_1_37 cse_13;
let cse_17 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12330512) ec51394_8020_1_37 cse_13;
let cse_18 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12330512) ec51394_8020_1_37 cse_13;
let cse_19 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_14;
let cse_20 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev cse_14;
let cse_21 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul cse_14;
let cse_22 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE cse_14;
let cse_23 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM cse_14;
let cse_24 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT cse_14;
let cse_25 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP cse_14;
let cse_26 := cse_16 ec51394_8020_1_32 ec51394_8020_1_64 cse_12 cse_15;
let cse_27 := cse_16 ec51394_8020_1_31 cse_8 cse_11 cse_26;
let cse_28 := cse_17 ec51394_8020_1_30 cse_4 cse_10 cse_27;
let cse_29 := cse_16 ec51394_8020_1_30 cse_4 cse_10 cse_27;
let cse_30 := cse_16 ec51394_8020_1_29 cse_7 ec51394_8020_1_100 cse_29;
let cse_31 := cse_16 ec51394_8020_1_26 ec51394_8020_1_6 ec51394_8020_1_91 cse_30;
let cse_32 := cse_16 ec51394_8020_1_23 ec51394_8020_1_8 ec51394_8020_1_81 cse_31;
let cse_33 := cse_16 ec51394_8020_1_19 ec51394_8020_1_7 ec51394_8020_1_71 cse_32;
let cse_34 := cse_16 ec51394_8020_1_10 ec51394_8020_1_36 ec51394_8020_1_35 cse_33;
let cse_35 := cse_18 ec51394_8020_1_10 ec51394_8020_1_36 ec51394_8020_1_35 cse_33;
let cse_36 := cse_16 ec51394_8020_1_0 ec51394_8020_1_5 ec51394_8020_1_24 cse_34;
@Classical.byContradiction (@LE.le Real (@Preorder.toLE Real Real.instPreorder) cse_6 cse_3) fun (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) cse_6 cse_3)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 12330512) ec51394_8020_1_37 cse_13 (Nat.add ec51394_8020_1_109 ec51394_8020_1_110) (cse_19 ec51394_8020_1_109 ec51394_8020_1_110 Bool.true Bool.false (cse_19 ec51394_8020_1_101 ec51394_8020_1_106 Bool.true Bool.false (cse_19 ec51394_8020_1_92 ec51394_8020_1_47 Bool.true Bool.true (cse_21 ec51394_8020_1_89 Bool.true (nat_lit 15) (cse_24 cse_7 cse_8 ec51394_8020_1_60 ec51394_8020_1_65 (cse_18 ec51394_8020_1_29 cse_7 ec51394_8020_1_100 cse_29) (cse_17 ec51394_8020_1_31 cse_8 cse_11 cse_26) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true cse_3 cse_6 (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe cse_6 cse_3 h) (cse_9.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_8020_1_61 cse_0 ec51394_8020_1_111 cse_1))))) (cse_21 ec51394_8020_1_43 Bool.true (nat_lit 1061649) (cse_24 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_8020_1_16 (nat_lit 0) ec51394_8020_1_41 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM cse_14) (cse_17 (nat_lit 1) ec51394_8020_1_16 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12330512)) cse_36) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (cse_19 ec51394_8020_1_74 ec51394_8020_1_104 Bool.false Bool.false (cse_21 ec51394_8020_1_72 Bool.false (nat_lit 1061649) (cse_20 ec51394_8020_1_16 ec51394_8020_1_36 ec51394_8020_1_40 ec51394_8020_1_46 (cse_18 (nat_lit 1) ec51394_8020_1_16 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12330512)) cse_36) (cse_17 ec51394_8020_1_10 ec51394_8020_1_36 ec51394_8020_1_35 cse_33) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec51394_8020_1_36 ec51394_8020_1_16 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo))) (cse_19 ec51394_8020_1_93 ec51394_8020_1_97 Bool.false Bool.false (cse_21 ec51394_8020_1_90 Bool.false (nat_lit 15) (cse_20 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5000) cse_4) cse_7 ec51394_8020_1_67 ec51394_8020_1_58 (cse_23 cse_4 ec51394_8020_1_63 (nat_lit 5000) (cse_18 ec51394_8020_1_30 cse_4 cse_10 cse_27)) (cse_17 ec51394_8020_1_29 cse_7 ec51394_8020_1_100 cse_29) cse_9.2.1)) (cse_21 ec51394_8020_1_95 Bool.false (nat_lit 15) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq cse_14 cse_8 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) cse_4) ec51394_8020_1_66 ec51394_8020_1_68 (cse_18 ec51394_8020_1_31 cse_8 cse_11 cse_26) (cse_25 cse_4 ec51394_8020_1_62 (nat_lit 4) cse_28) (cse_5 ec51394_8020_1_11 (@Eq.refl Bool Bool.true)).2.2.1))))) (cse_19 ec51394_8020_1_108 ec51394_8020_1_107 Bool.false Bool.false (cse_19 ec51394_8020_1_87 ec51394_8020_1_103 Bool.false Bool.false (cse_21 ec51394_8020_1_85 Bool.false (nat_lit 79935) (cse_20 ec51394_8020_1_5 ec51394_8020_1_64 ec51394_8020_1_44 ec51394_8020_1_70 (cse_18 ec51394_8020_1_0 ec51394_8020_1_5 ec51394_8020_1_24 cse_34) (cse_17 ec51394_8020_1_32 ec51394_8020_1_64 cse_12 cse_15) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec51394_8020_1_61 Bool.false (nat_lit 10000) (nat_lit 1) ec51394_8020_1_51))) (cse_19 ec51394_8020_1_99 ec51394_8020_1_80 Bool.false Bool.false (cse_21 ec51394_8020_1_98 Bool.false (nat_lit 79935) (cse_20 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec51394_8020_1_13 ec51394_8020_1_8) ec51394_8020_1_5 ec51394_8020_1_82 ec51394_8020_1_42 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM cse_14 ec51394_8020_1_13 ec51394_8020_1_8 ec51394_8020_1_52 ec51394_8020_1_53 (cse_23 ec51394_8020_1_7 ec51394_8020_1_50 (nat_lit 4) (cse_18 ec51394_8020_1_19 ec51394_8020_1_7 ec51394_8020_1_71 cse_32)) (cse_18 ec51394_8020_1_23 ec51394_8020_1_8 ec51394_8020_1_81 cse_31)) (cse_17 ec51394_8020_1_0 ec51394_8020_1_5 ec51394_8020_1_24 cse_34) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10000) (nat_lit 4) (nat_lit 2) (nat_lit 625) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)))) (cse_21 ec51394_8020_1_75 Bool.false (nat_lit 319743) (cse_20 ec51394_8020_1_36 ec51394_8020_1_7 ec51394_8020_1_45 ec51394_8020_1_48 cse_35 (cse_17 ec51394_8020_1_19 ec51394_8020_1_7 ec51394_8020_1_71 cse_32) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true))))) (cse_19 ec51394_8020_1_88 ec51394_8020_1_102 Bool.false Bool.false (cse_21 ec51394_8020_1_84 Bool.false (nat_lit 79935) (cse_20 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec51394_8020_1_6) ec51394_8020_1_8 ec51394_8020_1_59 ec51394_8020_1_54 (cse_23 ec51394_8020_1_6 ec51394_8020_1_56 (nat_lit 4) (cse_18 ec51394_8020_1_26 ec51394_8020_1_6 ec51394_8020_1_91 cse_30)) (cse_17 ec51394_8020_1_23 ec51394_8020_1_8 ec51394_8020_1_81 cse_31) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 625) (nat_lit 4) (nat_lit 5) (@Eq.refl Bool Bool.true)))) (cse_19 ec51394_8020_1_86 ec51394_8020_1_96 Bool.false Bool.false (cse_21 ec51394_8020_1_83 Bool.false (nat_lit 1248) (cse_22 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec51394_8020_1_36) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec51394_8020_1_6) ec51394_8020_1_49 ec51394_8020_1_57 (cse_23 ec51394_8020_1_36 ec51394_8020_1_45 (nat_lit 594) cse_35) (cse_25 ec51394_8020_1_6 ec51394_8020_1_55 (nat_lit 256) (cse_17 ec51394_8020_1_26 ec51394_8020_1_6 ec51394_8020_1_91 cse_30)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)).1)) (cse_21 ec51394_8020_1_94 Bool.false (nat_lit 79935) (cse_22 ec51394_8020_1_64 cse_4 ec51394_8020_1_69 ec51394_8020_1_62 (cse_18 ec51394_8020_1_32 ec51394_8020_1_64 cse_12 cse_15) cse_28 (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec51394_8020_1_61 cse_0 cse_1 ec51394_8020_1_111))))))) (@Eq.refl Bool Bool.true))))
    have inc : allowance p d + 10000 * Real.log p.W ^ 2 ≤ allowance p (d + 1) := by
      rw [allowance_succ]
      exact add_le_add_right hr.fan _
    -- Fan split both components lane by lane.
    have pair (i) :=
      (split S U (lead x i) hl hu (fun e => (wx i e).1) (hx.lead i)).prod
        (split S U (full x i) hl hu (fun e => (wx i e).2) (hx.full i))
    refine ((Can.pi pair).mono (by simp [fanFee, mul_add])).map
      (fun _ z j i => ((z i).1 j, (z i).2 j)) ?_
    intro T f z hz
    constructor
    · funext i e
      simp only [Finset.sum_apply]
      apply Prod.ext
      · rw [Prod.fst_sum]
        exact (hz i).1.1 e
      · rw [Prod.snd_sum]
        exact (hz i).2.1 e
    · exact fun j i => ((hz i).1.2.1 j).pair ((hz i).2.2.1 j)
    · exact fun j i e => ⟨((hz i).1.2.2 e j).mono inc, ((hz i).2.2.2 e j).mono inc⟩
  · intro S n x d hx wx hd
    have hl := allowance_nonneg p d
    have hu : allowance p d ≤ p.B ^ 4 := hr.fits hd
    have inc : allowance p d + 1000 * Real.log p.B ≤ allowance p (d + 1) := by
      rw [allowance_succ]
      exact add_le_add_right hr.gap _
    -- Likewise for a gap split.
    have pair (i) :=
      (hg.gap S p.Kcom (lead x i) hl hu (fun e => (wx i e).1) (hx.lead i)).prod
        (hg.gap S p.Kcom (full x i) hl hu (fun e => (wx i e).2) (hx.full i))
    refine ((Can.pi pair).mono (by simp [fee, mul_add])).map
      (fun _ z => (fun i => ((z i).1.1, (z i).2.1), fun i => ((z i).1.2, (z i).2.2))) ?_
    intro T f z hz
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · funext i e
      exact Prod.ext ((hz i).1.1 e) ((hz i).2.1 e)
    · exact fun i => (hz i).1.2.1.pair (hz i).2.2.1
    · exact fun i => (hz i).1.2.2.1.pair (hz i).2.2.2.1
    · exact fun i e => ⟨((hz i).1.2.2.2.1 e).mono inc, ((hz i).2.2.2.2.1 e).mono inc⟩
    · exact fun i e => ⟨((hz i).1.2.2.2.2 e).mono inc, ((hz i).2.2.2.2.2 e).mono inc⟩

/-! ### One branch -/

/-! ### Two-branch step and iteration

The loop invariant alternates between two types of prefixes:
`CanRun s d` after a gap split at stage `d`, and
`CanEnd s d` after following that by a fork (stage `d+1`).

After a gap split we keep as live variables the initial lower packet `a`
and the latest upper packet `v`. After a fork, `a` and its output.
All other packets needed for the certificate can be quantified
existentially. Thus we do not have to relate internal variables of the
computation between different states.
-/

end Build

open Build Birth

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end

theorem solution : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Build.toolkit_q846_oai := @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Build.toolkit_q846_oai
