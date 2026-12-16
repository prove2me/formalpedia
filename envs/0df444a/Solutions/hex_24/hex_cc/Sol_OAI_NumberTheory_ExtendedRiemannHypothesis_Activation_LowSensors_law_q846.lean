-- Prove2me | solution 1 for OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors.law_q846
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T16:36:46.874396+00:00
-- url     : https://prove2.me/submissions/879c778a-6f82-44e1-9fa0-cfdee68865a5

import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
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
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Squarefree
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
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Order.Interval.Finset.Nat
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
import Mathlib.RingTheory.MvPowerSeries.Rename
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Lattice
import Definitions.hex_84.hex_53.Def_OAIQ846ER012
import Definitions.hex_7a.hex_04.Def_OAIQ846ER037

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Bose_Signal
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.powers_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.lin_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.lin_unit _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.share_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.share_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Signals

Signals in a Bose system: a polynomial for each label. A few pointwise algebra maps
used throughout ERH Chapters on pressure and its applications.
-/

section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

namespace Signal

variable {R S L L' X Y Z : Type} [CommRing R] [CommRing S]

theorem rename_apply (f : X → Y) (z : Signal R L X) (l : L) :
    rename f z l = MvPolynomial.rename f (z l) := rfl

@[simp]
theorem rename_id (z : Signal R L X) : rename id z = z := by
  funext l
  simp [rename_apply]

theorem rename_rename (f : X → Y) (g : Y → Z) (z : Signal R L X) :
    rename g (rename f z) = rename (g ∘ f) z :=
  funext fun _ => MvPolynomial.rename_rename _ _ _

end Signal

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Bose_Weight
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Weights

Weights used with Bose systems: one power series for each label.
-/

section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

namespace BoseWeight

variable {R S L L' X Y Z : Type} [CommRing R] [CommRing S]

theorem rename_apply [Finite X] (f : X → Y) (z : BoseWeight R L X) (l : L) :
    rename f z l = MvPowerSeries.rename f (z l) := rfl

@[simp]
theorem rename_id [Finite X] (z : BoseWeight R L X) : rename id z = z := by
  funext l
  simp [rename_apply]

theorem rename_rename [Finite X] [Finite Y] (f : X → Y) (g : Y → Z) (z : BoseWeight R L X) :
    rename g (rename f z) = rename (g ∘ f) z :=
  funext fun _ => MvPowerSeries.rename_rename _ _ _

end BoseWeight

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_PL_Pair
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_finite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_nonempty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sites with intercepts

`Pair` is also an affine functional on the momentum plane:
`p P = ⟪p.site, P⟫ + p.b`.
-/

section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

namespace Pair

variable (p q : Pair) (r : ℝ) (P : Plane)

variable {ι : Type*}

lemma lipschitz : LipschitzWith ‖p.site‖₊ p := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [apply_def, add_sub_add_right_eq_sub, ← inner_sub_right,
    dist_eq_norm]
  exact abs_real_inner_le_norm ..

end Pair
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_PL_Basic
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_finite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_nonempty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Piecewise affine functions

`PL` functions on the momentum plane are by definition built from affine pairs by finite
lattice operations. Here we develop the basic pointwise vector lattice API on `PL`.
-/

section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

namespace IsPL

variable {f g : Plane → ℝ}

lemma exists_lipschitz (hf : IsPL f) : ∃ K, LipschitzWith K f := by
  induction hf with
  | pair p => exact ⟨_, p.lipschitz⟩
  | sup _ _ h k => exact ⟨_, h.choose_spec.max k.choose_spec⟩
  | inf _ _ h k => exact ⟨_, h.choose_spec.min k.choose_spec⟩

end IsPL

namespace PL
variable (f g : PL) (c : ℝ) (P : Plane)

lemma exists_lipschitz : ∃ K, LipschitzWith K f := f.isPL.exists_lipschitz

lemma continuous : Continuous f := f.exists_lipschitz.choose_spec.continuous

instance instContinuousMapClassPlaneReal : ContinuousMapClass PL Plane ℝ where
  map_continuous := continuous

end PL

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Bose_Basic
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_finite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_nonempty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.instFiniteSpace _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Elementary tap rules

Functoriality of taps under embeddings, coefficient maps and label pullbacks,
and elementary closure properties.
-/

section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

open OAI.NumberTheory.Transcendence.Tensor

variable {R S L L' X Y Z : Type} [CommRing R] [CommRing S]
  {T : Bose R L X} {U : Bose R L Y}
  {x y : Signal R L X} {a : Pair} {f g : PL}

/-! ## Functoriality -/

section transport

variable {V : Bose S L' Y}

/-- Transport tap derivations when primitive taps can be transported. -/
lemma Taps.transport (hx : T.Taps x a) (F : Signal R L X →+* Signal S L' Y)
    (ht : ∀ i, V.Taps (F (T.tap i)) (T.loc i))
    (hr : ∀ x, V.Taps (F (Signal.var x)) (T.row x))
    (hc : ∀ {z : L → R} {s}, T.label.center.Has s z → V.Taps (F (Signal.C z)) ⟨s, 0⟩) :
    V.Taps (F x) a := by
  induction hx with
  | tap i => exact ht i
  | row x => exact hr x
  | has hz => exact hc hz
  | zero => rw [map_zero]; exact .zero _
  | add _ _ ix iy => rw [map_add]; exact .add ix iy
  | mul _ _ ix iy => rw [map_mul]; exact .mul ix iy
  | convex _ _ hu hv huv ia ib => exact .convex ia ib hu hv huv
  | lower _ h ix => exact .lower ix h

lemma Read.transport (hx : T.Read x f) (F : Signal R L X →+ Signal S L' Y)
    (ht : ∀ {x a}, T.Taps x a → V.Taps (F x) a) :
    V.Read (F x) f := by
  induction hx with
  | tap h => exact .tap (ht h)
  | add _ _ ix iy => rw [map_add]; exact .add ix iy
  | sup _ _ ix iy => exact .sup ix iy
  | mono _ h ix => exact .mono ix h

end transport

lemma Embeds.taps {e : X → Y} (h : T.Embeds U e) (hx : T.Taps x a) :
    U.Taps (Signal.rename e x) a := by
  refine hx.transport (Signal.rename e).toRingHom h.tap (fun u => ?_) (fun hz => ?_)
  · simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Signal.rename_var, ← h.row]
    exact .row _
  · simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Signal.rename_C]
    exact .has fun _ _ hr => hz (h.label hr)

lemma Embeds.read {e : X → Y} (h : T.Embeds U e) (hx : T.Read x f) :
    U.Read (Signal.rename e x) f :=
  hx.transport (Signal.rename e).toAddMonoidHom h.taps

/-! ## Embeddings -/

lemma embeds_id {T' : Bose R L X}
    (hl : T.label.center ≤ T'.label.center) (hr : T'.row = T.row)
    (ht : ∀ i, T'.Taps (T.tap i) (T.loc i)) :
    T.Embeds T' id where
  inj := Function.injective_id
  label := hl
  row u := congrFun hr u
  tap i := by simpa only [Signal.rename_id] using ht i

lemma Embeds.refl (T : Bose R L X) : T.Embeds T id := embeds_id le_rfl rfl Taps.tap

lemma Embeds.trans {V : Bose R L Z} {e : X → Y} {d : Y → Z}
    (h : T.Embeds U e) (h' : U.Embeds V d) : T.Embeds V (d ∘ e) where
  inj := h'.inj.comp h.inj
  label := h.label.trans h'.label
  row u := (h'.row _).trans (h.row _)
  tap i := by rw [← Signal.rename_rename]; exact h'.taps (h.tap i)

lemma embeds_addRows (T : Bose R L X) (r : Y → Pair) :
    T.Embeds (T.addRows r) Sum.inl where
  inj := Sum.inl_injective
  label := le_rfl
  row _ := rfl
  tap i := Taps.tap (T := T.addRows r) i

lemma Embeds.addRows {r : Z → Pair} {e : X ⊕ Z → Y}
    (h : T.Embeds U (e ∘ Sum.inl)) (hi : Function.Injective e)
    (hr : ∀ z, U.row (e (.inr z)) = r z) : (T.addRows r).Embeds U e where
  inj := hi
  label := h.label
  row := Sum.rec h.row hr
  tap i := by
    change U.Taps (Signal.rename e (Signal.rename Sum.inl (T.tap i))) (T.loc i)
    rw [Signal.rename_rename]
    exact h.tap i

section
variable {J : Type} [Finite J] (T : Bose R L X) (b : J → Pair) (z : J → Signal R L X)

lemma embeds_addTaps : T.Embeds (T.addTaps b z) id :=
  embeds_id le_rfl rfl fun i => Taps.tap (T := T.addTaps b z) (Sum.inl i)

end

lemma Embeds.addTaps {J : Type} [Finite J] {b : J → Pair} {z : J → Signal R L X}
    {e : X → Y} (h : T.Embeds U e)
    (ht : ∀ j, U.Taps (Signal.rename e (z j)) (b j)) :
    (T.addTaps b z).Embeds U e where
  inj := h.inj
  label := h.label
  row := h.row
  tap := by
    rintro (i | j)
    · exact h.tap i
    · exact ht j

/-! ## Linear operations -/

lemma Taps.center (z : L → R) : T.Taps (Signal.C z) 0 :=
  .has fun _ _ hr => congrArg z (hr.2 rfl)

lemma Taps.sum {ι : Type*} {s : Finset ι} {z : ι → Signal R L X}
    (h : ∀ i ∈ s, T.Taps (z i) a) : T.Taps (∑ i ∈ s, z i) a :=
  Finset.sum_induction _ (fun x => T.Taps x a) (fun _ _ => Taps.add) (.zero _) h

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Mask_Apply
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.powers_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.lin_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.lin_unit _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Applying masks

Adding one mask or a finite family to a Bose system. When adding
a family, the inputs of the masks must all be signals of the original
system (hence no input depends on the new rows of another mask).
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable {R L X α : Type} [CommRing R]

namespace Mask

variable (M : Mask)

lemma sum_share (j : M.Y → X) (z : Signal R L X) :
    ∑ c, M.share j z c = z := by
  rw [Fintype.sum_option]
  simp

end Mask

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Gain_VTag
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Virtual tags

A `VTag` is a certificate obtainable after some sequence of cheap mask steps.
It should remain obtainable even when starting at an arbitrary extended system;
this way we'll be able to concatenate the paths required for several certificates.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

variable {R L X Y : Type} [CommRing R]

variable {T : Bose R L X} {U : Bose R L Y} {p n : ℕ} {z : L → R} {req : PL → Prop}

lemma VTag.mono (hz : T.VTag p n z req) {req' : PL → Prop} (h : ∀ g, req g → req' g) :
    T.VTag p n z req' := by
  intro _ _ _ _ he _ hε
  obtain ⟨Z, V, d, hp, g, ht, hr⟩ := hz he hε
  exact ⟨Z, V, d, hp, g, ht, h g hr⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Holds
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_finite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_nonempty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.instFiniteSpace _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.powers_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.lin_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.lin_unit _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData.loweredDual_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.share_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.share_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideFacet_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideFacet_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_pair _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_dual _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pricing.adjust_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.center_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.comap_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.comap_encode _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.comap_id _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copies_empty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copies_le_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copies_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copy_const _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copy_le_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.expand_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.has_atom _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.has_const _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.has_copy _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.join_const _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.join_le_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.map_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.map_id _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_finset_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_layout_encode _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.separates_map_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_layout _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_map _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_append _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_cons _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_nil _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# From holdings to taps

We allow "free" holdings in the virtual tests, not just literally local
information. Every such holding is also an available tap, with intercept 0.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
open OAI.NumberTheory.Transcendence.Tensor Function

variable {R L X : Type} [CommRing R] [Finite L] {T : Bose R L X} {s : Plane}

/-- A held label signal (at a site) tapped at intercept zero. -/
theorem Taps.holds {z : L → R} (h : T.label.center.Holds s z) :
    T.Taps (Signal.C z) ⟨s, 0⟩ := by
  suffices ∀ {u : Plane} {A : Type} {x : L → A}, T.label.center.Holds u x →
      ∀ f : A → R, T.Taps (Signal.C (f ∘ x)) ⟨u, 0⟩ from this h id
  intro u A x hx
  induction hx with
  | actual h =>
      intro f
      exact .has (fun _ _ e => congrArg f (h e))
  | @segment u v _ _ _ _ a b ha hb hab ih₁ ih₂ =>
      intro f
      have : a • (⟨u, 0⟩ : Pair) + b • (⟨v, 0⟩ : Pair) = ⟨a • u + b • v, 0⟩ :=
        Pair.ext rfl (by simp)
      rw [← this]
      exact .convex (ih₁ f) (ih₂ f) ha hb hab
  | @combine _ A B _ x y z' _ _ h ihx ihy =>
      intro f
      classical
      have hfac : FactorsThrough (f ∘ z') (fun l => (x l, y l)) :=
        fun _ _ e => congrArg f (h _ _ (Prod.mk.inj e).1 (Prod.mk.inj e).2)
      obtain ⟨g, eq⟩ := (factorsThrough_iff _).mp hfac
      -- Expand a function of both signals as a sum over the first signal's range.
      let δ (a b : A) : R := if a = b then 1 else 0
      let I := (Set.finite_range x).toFinset
      have : f ∘ z' = ∑ a ∈ I, (δ a ∘ x) * ((g ∘ Prod.mk a) ∘ y) := by
        rw [eq]
        funext l
        have : x l ∈ I := by simp [I]
        simp [Finset.sum_apply, δ, this]
      rw [this, map_sum]
      apply Taps.sum
      intro a _
      rw [map_mul]
      simpa only [zero_add] using (ihx (δ a)).mul (ihy (g ∘ Prod.mk a))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_LogInterval
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Logarithmic intervals

Small distances between logarithms control distances multiplicatively, and conversely.
Throughout, the scale variable is positive.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation

open Real

variable {s t r z : ℝ}

/-- The closed interval centered on `exp z` in logarithmic coordinates. -/
lemma mem_log_Icc :
    s ∈ Set.Icc (exp (z - r)) (exp (z + r)) ↔ 0 < s ∧ |log s - z| ≤ r := by
  constructor
  · rintro ⟨hs₁, hs₂⟩
    have hs := (exp_pos _).trans_le hs₁
    rw [← le_log_iff_exp_le hs] at hs₁
    rw [← log_le_iff_le_exp hs] at hs₂
    exact ⟨hs, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · rw [abs_le]
    rintro ⟨hs, hs₁, hs₂⟩
    exact ⟨(le_log_iff_exp_le hs).mp (by linarith),
      (log_le_iff_le_exp hs).mp (by linarith)⟩

lemma abs_sub_le_of_log_close
    (hs : 0 < s) (ht : 0 < t) (hr : r ≤ 1) (h : |log s - log t| ≤ r) :
    |s - t| ≤ 2 * r * s := by
  rw [abs_sub_comm] at h ⊢
  rw [← div_le_iff₀ hs]
  convert (abs_exp_sub_one_le (h.trans hr)).trans
    (mul_le_mul_of_nonneg_left h (by norm_num)) using 1
  all_goals try with_reducible_and_instances rfl
  rw [exp_sub, exp_log ht, exp_log hs, div_sub_one hs.ne']
  rw [abs_div, abs_of_pos hs]

lemma le_abs_sub_of_log_far
    (hs : 0 < s) (ht : 0 < t) (hr : r ≤ 1) (h : r ≤ |log s - log t|) :
    r * s ≤ 2 * |s - t| := by
  rcases le_total r 0 with hr' | hr'
  · exact (mul_nonpos_of_nonpos_of_nonneg hr' hs.le).trans (by positivity)
  have hexp := add_one_le_exp r
  rcases le_abs.mp h with h | h
  · have h' := hexp.trans (exp_le_exp.mpr h)
    rw [exp_sub, exp_log hs, exp_log ht, le_div_iff₀ ht] at h'
    calc
      _ = r * (s - t) + r * t := by ring
      _ ≤ |s - t| + |s - t| := by
        refine add_le_add ?_ (le_trans ?_ (le_abs_self _))
        · exact (mul_le_mul_of_nonneg_left (le_abs_self _) hr').trans
            (mul_le_of_le_one_left (abs_nonneg _) hr)
        · linarith
      _ = _ := by ring
  · rw [neg_sub] at h
    have h' := hexp.trans (exp_le_exp.mpr h)
    rw [exp_sub, exp_log ht, exp_log hs, le_div_iff₀ hs] at h'
    linarith [neg_le_abs (s - t), abs_nonneg (s - t)]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Sensor_Tent
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Horizontal sensor profiles

Chapter "Activation" defines two-clause *sensors*: the increasing branch is
tapped on the input minus a fresh row, and the decreasing branch on that row.
This file is the geometry/data for sensors. Both branches are finite maxima of
lines; often, outside the gain lemma, each is just one line.

We permit sensors with nonpositive peak and decreasing branch with nonpositive
intercept. Only essential strict conditions at horizontal coordinate 0: first
branch negative and strictly below second branch, and a unique prescribed
top line for the decreasing branch at 0. These conditions are preserved by
lowering both branches uniformly, even by amounts larger than the peak.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
open Filter Topology

namespace Line

theorem mono {l : Line} (h : 0 ≤ l.a) : Monotone l :=
  fun _ _ h' ↦ add_le_add_left (mul_le_mul_of_nonneg_left h' h) _

end Line

namespace Tent

variable (t : Tent) {x y : ℝ}

theorem head_le (x : ℝ) (i : t.I) : t.head i x ≤ t.f x :=
  Finset.le_sup' (t.head · x) (Finset.mem_univ i)

theorem row_le (x : ℝ) : t.row x ≤ t.g x :=
  Finset.le_sup' (t.branch · x) (Finset.mem_univ none)

theorem f_le : t.f x ≤ y ↔ ∀ i, t.head i x ≤ y := by simp [f]

theorem g_le : t.g x ≤ y ↔ t.row x ≤ y ∧ ∀ j, t.side j x ≤ y := by simp [g, branch, Option.forall]

theorem f_mono : Monotone t.f := fun _ _ h ↦
  Finset.sup'_mono_fun (fun i _ ↦ Line.mono (t.head_pos i).le h)

@[simp] theorem g_zero : t.g 0 = t.row.b := by
  refine le_antisymm (t.g_le.mpr ⟨by simp, fun j ↦ ?_⟩) (by simpa using t.row_le 0)
  simpa using (t.side_lt j).le

theorem ValidCut.nonpos {t : Tent} {d : ℝ} (h : t.ValidCut d) (hx : x ≤ d) :
    t.W x ≤ 0 :=
  (min_le_left _ _).trans ((t.f_mono hx).trans h.2.1)

@[simp] theorem f_straight (u v : Line) (hu hv hn hl) (x : ℝ) :
    (straight u v hu hv hn hl).f x = u x :=
  le_antisymm ((f_le _).mpr fun _ ↦ le_rfl) (head_le (straight u v hu hv hn hl) x ())

@[simp] theorem g_straight (u v : Line) (hu hv hn hl) (x : ℝ) :
    (straight u v hu hv hn hl).g x = v x :=
  le_antisymm ((g_le _).mpr ⟨le_rfl, fun i ↦ Empty.elim i⟩) (row_le (straight u v hu hv hn hl) _)

@[simp] theorem f_lower (r x : ℝ) : (t.lower r).f x = t.f x - max r 0 := by
  apply eq_of_forall_ge_iff
  intro
  simp only [f_le, sub_le_iff_le_add, lower, Line.lower_apply]

@[simp] theorem g_lower (r x : ℝ) : (t.lower r).g x = t.g x - max r 0 := by
  apply eq_of_forall_ge_iff
  intro
  simp only [g_le, sub_le_iff_le_add, lower, Line.lower_apply]

@[simp] theorem W_lower (r x : ℝ) : (t.lower r).W x = t.W x - max r 0 := by
  simp [W, sub_eq_add_neg, min_add_add_right]

end Tent

namespace Sensors

variable {R R' L : Type} (S T : Sensors R L)

variable {S} {z : L → R} {t : Tent}

theorem Has.inl (h : S.Has z t) : (S ++ T).Has z t := by
  rcases h with ⟨i, rfl, rfl⟩
  exact ⟨Sum.inl i, rfl, rfl⟩

theorem Has.inr (h : S.Has z t) : (T ++ S).Has z t := by
  rcases h with ⟨i, rfl, rfl⟩
  exact ⟨Sum.inr i, rfl, rfl⟩

theorem Has.map (f : R → R') (h : S.Has z t) : (S.map f).Has (f ∘ z) t := by
  rcases h with ⟨i, rfl, rfl⟩
  exact ⟨i, rfl, rfl⟩

end Sensors
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Low_Near
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Straight sensor centered at one scale

The simple tents used for low and high sensors. The positive part reaches
slope near `a` about scale `S`, falling steeply to zero on either side.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent

open Real

variable {a C S : ℝ}

variable (ha : 0 < a) (hC : a < C) (hS : 0 < S) {s r : ℝ}

lemma f_near (s : ℝ) : (near ha hC hS).f s = a * s + C * (s - S) := by
  simp only [near, f_straight, Line.mk_apply]
  ring

lemma g_near (s : ℝ) : (near ha hC hS).g s = a * s - C * (s - S) := by
  simp only [near, g_straight, Line.mk_apply]
  ring

lemma W_near (s : ℝ) : (near ha hC hS).W s = a * s - C * |s - S| := by
  rw [W, f_near, g_near, sub_eq_add_neg (a * s), min_add_add_left]
  have hm (x : ℝ) : min x (-x) = -|x| := by
    change min x (-x) = -max x (-x)
    simpa only [min_comm, neg_neg] using min_neg_neg x (-x)
  rw [hm, abs_mul, abs_of_pos (ha.trans hC)]
  rfl

lemma near_left (hs : s < S) : (near ha hC hS).f s < (near ha hC hS).g s := by
  rw [f_near, g_near]
  linarith only [mul_neg_of_pos_of_neg (ha.trans hC) (sub_neg.mpr hs)]

lemma near_validCut (hs : 0 < s) (hs' : s ≤ S / 2) : (near ha hC hS).ValidCut s := by
  refine ⟨hs, ?_, (near_left _ _ _ (hs'.trans_lt (half_lt_self hS))).le⟩
  rw [f_near]
  have hn : s - S ≤ -s := by linarith
  linarith only [mul_le_mul_of_nonneg_left hn (ha.trans hC).le,
    mul_le_mul_of_nonneg_right hC.le hs.le]

lemma near_reach (hs : 0 < s) (hr : r ≤ 1) (h : |log s - log S| ≤ r) :
    (a - C * (2 * r)) * s ≤ (near ha hC hS).W s := by
  rw [W_near, sub_mul, mul_assoc]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left
    (abs_sub_le_of_log_close hs hS hr h) (ha.trans hC).le) _

lemma near_support (hr : r ≤ 1) (hsteep : 2 * a < C * r)
    (h : 0 ≤ (near ha hC hS).W s) : 0 < s ∧ |log s - log S| < r := by
  let t := near ha hC hS
  have hs : 0 < s :=
    lt_of_not_ge fun hn => (not_lt_of_ge (h.trans (min_le_left _ _)))
      ((t.f_mono hn).trans_lt t.f_neg)
  refine ⟨hs, lt_of_not_ge fun hfar => ?_⟩
  rw [W_near, sub_nonneg] at h
  have hd := le_abs_sub_of_log_far hs hS hr hfar
  linarith only [h, mul_le_mul_of_nonneg_left hd (ha.trans hC).le,
    mul_lt_mul_of_pos_right hsteep hs]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Low_Tune
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors.Resolution.instFintypeIndex _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Choosing the low sensor resolution

Two errors must be kept small: one from the finite resolution of the tents,
and one (entropy) per installed sensor. The latter decays exponentially in
the parameter used to pay archimedean expenses.

For convenience we take archimedean parameter `3 * b`, and tune the resolution
using `η = exp (-b)`. There will be only `O(1 / η²)` sensors per low signal,
up to polynomial factors in `b`. This variant of the choice in the paper
uses our *polynomial* bounds on the parameters of the low signals.

Here we record sufficient inequalities as `Tuned`.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors

open Filter Real
open scoped Topology

lemma Resolution.eventually_tuned (L : ℝ) (d : ℕ) :
    ∀ᶠ b : ℝ in atTop, ∃ r : Resolution, r.Tuned L (b ^ d) b := by
  have base (k : ℕ) : Tendsto (fun b => exp (-b) * (b ^ d) ^ k) atTop (𝓝 0) := by
    simpa only [pow_mul, mul_comm] using tendsto_pow_mul_exp_neg_atTop_nhds_zero (d * k)
  have lengths : Tendsto (fun b => L + 8 * (exp (-b) * (b ^ d) ^ 1)) atTop (𝓝 L) := by
    simpa only [mul_zero, add_zero] using ((base 1).const_mul 8).const_add L
  -- After multiplying both errors by the count bound B = b^d and
  -- substituting η, the terms are polynomials times decaying exponentials.
  have cost := (lengths.mul ((base 2).const_mul 4)).add ((base 3).const_mul 8)
  have fee := ((base 2).const_mul (8 * L)).add
    (((tendsto_exp_neg_atTop_nhds_zero.pow 2).mul (base 3)).const_mul 8)
  simp only [mul_zero, add_zero] at cost fee
  filter_upwards [eventually_ge_atTop 2, tendsto_exp_neg_atTop_nhds_zero.eventually_le_const
    (show (0 : ℝ) < 1 / 16 by norm_num), cost.eventually_le_const zero_lt_one,
    fee.eventually_le_const zero_lt_one, (lengths.mul_const 12).eventually_le_const
      (lt_add_one (L * 12)), eventually_ge_atTop (L * 12 + 1)]
    with b hb hsmall hcost hfee hlen hb'
  have hB : 0 < b ^ d := pow_pos (by linarith only [hb]) _
  refine ⟨⟨exp (-b), exp_pos _, hsmall⟩, hb, hB, ?_, ?_, ?_⟩
  · apply (le_div_iff₀ hB).mpr
    refine le_of_eq_of_le ?_ hcost
    dsimp
    ring
  · apply (le_div_iff₀ hB).mpr
    refine le_of_eq_of_le ?_ hfee
    dsimp
    rw [show -(3 * b) = ((3 : ℕ) : ℝ) * (-b) by norm_num, exp_nat_mul]
    field_simp
    ring
  · refine le_of_eq_of_le ?_ (hlen.trans hb')
    dsimp <;> ring

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Primes_Band
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors.Resolution.instFintypeIndex _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bands

Finite unions of nondegenerate closed intervals in the positive reals, with a chosen
partition into intervals (allowed to touch at endpoints). These are used for the
regular bands of Definition a:regular and as frequency sets of low signals.
-/

section
noncomputable section

open Set

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

namespace Band

variable (B : Band)

lemma interval_subset {i} (hi : i ∈ B.intervals) : Icc i.1 i.2 ⊆ B.carrier :=
  fun _ hx ↦ B.mem_carrier.mpr ⟨i, hi, hx⟩

end Band

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Low_Net
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.S_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Band.card_div _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Band.card_single _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Band.carrier_single _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Band.logLength_div _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Band.logLength_single _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Low sensors: the profiles

Place straight tents along a logarithmic net in the frequency band. Some
tent reaches the required depth at each point near the band. Conversely a
tent is positive only in a slight enlargement of its corresponding interval.

Here we use a mesh of size `η²` and a relative slope increase of `4η`.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors.Resolution

open Primes Real Set

variable (r : Resolution)

private lemma mesh_pos : 0 < r.η ^ 2 := pow_pos r.pos _

/-! ### Logarithmic net -/

private lemma grid {a b x d : ℝ} (hd : 0 < d) (ha : a ≤ x) (hb : x ≤ b) :
    ∃ i : Fin (⌊(b - a) / d⌋₊ + 1), |x - (a + i.val * d)| ≤ d := by
  have hb' := Nat.floor_mono
    (div_le_div_of_nonneg_right (sub_le_sub_right hb a) hd.le)
  refine ⟨⟨_, Nat.lt_succ_of_le hb'⟩, ?_⟩
  have hl := (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr ha) hd.le))
  have hu := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one ((x - a) / d))
  dsimp
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma ratio_nonneg {B : Band} (I : ℝ × ℝ) (hI : I ∈ B.intervals) :
    0 ≤ (log I.2 - log I.1) / r.η ^ 2 :=
  div_nonneg (sub_nonneg.mpr (log_le_log (B.pos I hI) (B.lt I hI).le)) r.mesh_pos.le

lemma index_card_le (B : Band) :
    Fintype.card (r.Index B) ≤ B.logLength / r.η ^ 2 + B.card := by
  have hcard : Fintype.card (r.Index B) = ∑ I : B.intervals,
      Fintype.card (Fin (⌊(log I.val.2 - log I.val.1) / r.η ^ 2⌋₊ + 1)) :=
    Fintype.card_sigma
  simp only [hcard, Fintype.card_fin, Nat.cast_sum, Nat.cast_add, Nat.cast_one]
  calc
    _ ≤ ∑ I : B.intervals, ((log I.val.2 - log I.val.1) / r.η ^ 2 + 1) :=
      Finset.sum_le_sum fun I _ => add_le_add_left (Nat.floor_le (r.ratio_nonneg _ I.property)) _
    _ = _ := by
      simp only [Finset.sum_add_distrib, div_eq_mul_inv, ← Finset.sum_mul]
      rw [Finset.sum_coe_sort B.intervals (fun I => log I.2 - log I.1)]
      simp [Band.logLength, Band.card]

variable {B : Band} {x : ℝ}

private lemma center_mem (j : r.Index B) : r.center j ∈ B.carrier := by
  obtain ⟨⟨I, hI⟩, ⟨n, hn⟩⟩ := j
  apply B.interval_subset hI
  have hp := B.pos I hI
  change exp (log I.1 + n * r.η ^ 2) ∈ Icc I.1 I.2
  constructor
  · rw [← log_le_iff_le_exp hp]
    exact le_add_of_nonneg_right (by positivity)
  · rw [← le_log_iff_exp_le (hp.trans (B.lt I hI))]
    exact add_le_of_le_sub_left ((le_div_iff₀ r.mesh_pos).mp
      ((Nat.le_floor_iff (r.ratio_nonneg I hI)).mp (Nat.le_of_lt_succ hn)))

private lemma net (hx : x ∈ B.carrier) :
    ∃ j : r.Index B, |log x - log (r.center j)| ≤ r.η ^ 2 := by
  obtain ⟨I, hI, hlo, hhi⟩ := B.mem_carrier.mp hx
  obtain ⟨i, hi⟩ := grid r.mesh_pos (log_le_log (B.pos I hI) hlo)
    (log_le_log (B.pos_of_mem hx) hhi)
  exact ⟨⟨⟨I, hI⟩, i⟩, by simpa only [center, log_exp] using hi⟩

/-! ### Low sensor tents -/

variable {v s : ℝ}

lemma factor_le : 1 + 4 * r.η ≤ 3 / 2 := by linarith [r.small]

variable (hv : 0 < v)

lemma validCut {f : ℝ} (hf : 0 < f) (hf' : ∀ y ∈ B.carrier, f ≤ y) (j : r.Index B) :
    (r.tent hv j).ValidCut (f / 2) :=
  Tent.near_validCut _ _ _ (half_pos hf) (by gcongr; exact hf' _ (r.center_mem j))

lemma ceiling (j : r.Index B) (s : ℝ) :
    (r.tent hv j).W s ≤ (1 + 4 * r.η) * v * s := by
  rw [tent, Tent.W_near]
  exact sub_le_self _ (mul_nonneg (div_pos hv r.pos).le (abs_nonneg _))

/-- Low sensor coverage persists across a neighborhood of the band. -/
lemma reach (hx : x ∈ B.carrier) (hs : 0 < s) (h : |log s - log x| ≤ r.η ^ 2) :
    ∃ j : r.Index B, v * s ≤ (r.tent hv j).W s := by
  obtain ⟨j, hj⟩ := r.net hx
  have he : (1 + 4 * r.η) * v - v / r.η * (2 * (r.η ^ 2 + r.η ^ 2)) = v := by
    field_simp [r.pos.ne']
    ring
  exact ⟨j, le_trans (le_of_eq (congrArg (· * s) he.symm)) (Tent.near_reach _ _ _ hs
    (by nlinarith [r.pos, r.small]) ((abs_sub_le _ _ _).trans (add_le_add h hj)))⟩

lemma support (j : r.Index B) (h : 0 ≤ (r.tent hv j).W s) :
    0 < s ∧ ∃ x ∈ B.carrier, |log s - log x| ≤ 4 * r.η := by
  rw [tent] at h
  have hsteep : 2 * ((1 + 4 * r.η) * v) < v / r.η * (4 * r.η) := by
    rw [show v / r.η * (4 * r.η) = 4 * v by field_simp [r.pos.ne'], ← mul_assoc]
    exact mul_lt_mul_of_pos_right (by linarith [r.small]) hv
  obtain ⟨hs, hd⟩ := Tent.near_support _ _ _ (by linarith [r.small]) hsteep h
  exact ⟨hs, _, r.center_mem j, hd.le⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors.Resolution
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Angular_Defs
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.instContinuousMapClassPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instSigmaFiniteRealRayMeasure _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Two measures on the momentum plane

`angular` (μ) is supported on the unit circle; `radial` (Λ) uses in addition
the distance `r > 0` from the origin with measure `dr/r²`.
Both definitions use the Euclidean `Plane` itself as carrier, to ease writing
integrals and comparing piecewise linear profiles there.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open MeasureTheory OAI.NumberTheory.Transcendence.Tensor

lemma angular_def :
    angular = (2 : ENNReal)⁻¹ • (volume : Measure Plane).toSphere.map Subtype.val := by
  unfold angular
  rfl

lemma radial_def : radial = (angular.prod rayMeasure).map (fun x => x.2 • x.1) := by
  unfold radial
  rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Angular_Basic
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.instContinuousMapClassPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Basic properties of angular measure

`angular` is the measure on the unit circle assigning to an arc
the volume of its sector in the unit disk. We provide

* `ae_norm_angular`, `Continuous.integrable_angular`;
* `angular_univ`, `angular_real_univ`;
* `angular_pos` (positivity on opens meeting the circle);
* `measurePreserving_angular` (symmetry);
* `angular_real_strip_le` (a linear bound near each direction).
-/

section

open MeasureTheory OAI.NumberTheory.Transcendence.Tensor
open scoped Pointwise RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

lemma ae_norm_angular : ∀ᵐ x ∂angular, ‖x‖ = 1 := by
  rw [angular_def]
  apply Measure.ae_smul_measure
  rw [ae_map_iff measurable_subtype_coe.aemeasurable
    (measurableSet_eq_fun (by fun_prop) measurable_const)]
  exact .of_forall fun x => mem_sphere_zero_iff_norm.mp x.property

lemma _root_.Continuous.integrable_angular {E : Type*} [NormedAddCommGroup E]
    {f : Plane → E} (hf : Continuous f) : Integrable f angular := by
  have h : ∀ᵐ x ∂angular, x ∈ Metric.sphere (0 : Plane) 1 :=
    ae_norm_angular.mono fun _ hx => mem_sphere_zero_iff_norm.mpr hx
  rw [← Measure.restrict_eq_self_of_ae_mem h]
  exact hf.continuousOn.integrableOn_compact (isCompact_sphere _ _)

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Angular_Polar
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.instContinuousMapClassPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instSigmaFiniteRealRayMeasure _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Polar integration on Plane

This is a convenience wrapper around the spherical-coordinate change of
variables from Mathlib's `HaarToSphere`, in our carrier and normalization.
-/

section

open MeasureTheory OAI.NumberTheory.Transcendence.Tensor
open scoped ENNReal

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

lemma lintegral_polar {f : Plane → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x = ∫⁻ θ, ∫⁻ r in Set.Ioi (0 : ℝ),
      2 * ENNReal.ofReal r * f (r • θ) ∂volume ∂angular := by
  let e := homeomorphUnitSphereProd Plane
  let F := fun z => f (e.symm z).val
  have he := (volume : Measure Plane).measurePreserving_homeomorphUnitSphereProd
  rw [show Module.finrank ℝ Plane - 1 = 1 by simp [Plane]] at he
  have hF : Measurable F := by unfold F; fun_prop
  have H := he.lintegral_comp hF
  simp only [F, e, Homeomorph.symm_apply_apply] at H
  rw [lintegral_subtype_comap (measurableSet_singleton _).compl f, restrict_compl_singleton]
    at H
  rw [H, lintegral_prod _ hF.aemeasurable, angular_def, lintegral_smul_measure,
    lintegral_map (by fun_prop) measurable_subtype_coe, smul_eq_mul,
    ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_congr fun θ => ?_
  change ∫⁻ r : Set.Ioi (0 : ℝ), f (r.val • θ.val) ∂Measure.volumeIoiPow 1 = _
  rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  simp only [Pi.mul_apply, pow_one]
  rw [lintegral_subtype_comap measurableSet_Ioi (fun r => ENNReal.ofReal r * f (r • θ.val)),
    ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_congr fun r => ?_
  rw [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]

/-- Volume with a radial density, expressed in terms of the corresponding
density `h` in polar coordinates. -/
lemma polar_density {g h : ℝ → ℝ} (hg : Measurable g) (hh : Measurable h)
    (hrel : ∀ r : ℝ, 0 < r → 2 * r * g r = h r) :
    (volume : Measure Plane).withDensity (fun x => ENNReal.ofReal (g ‖x‖)) =
      (angular.prod ((volume.restrict (Set.Ioi (0 : ℝ))).withDensity
        (fun r => ENNReal.ofReal (h r)))).map (fun x => x.2 • x.1) := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf,
    lintegral_polar (by fun_prop), lintegral_map hf (by fun_prop),
    lintegral_prod _ (by fun_prop)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_norm_angular] with θ hθ
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
  simp only [Pi.mul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hθ, mul_one]
  rw [← hrel _ hr, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_ofNat, ← mul_assoc]

lemma radial_eq_density :
    radial = volume.withDensity (fun x => ENNReal.ofReal (2 * ‖x‖ ^ 3)⁻¹) := by
  rw [radial_def]
  refine (polar_density (g := fun r => (2 * r ^ 3)⁻¹) (by fun_prop) (by fun_prop) ?_).symm
  intro r hr
  field_simp

instance instSigmaFinitePlaneRadial : SigmaFinite radial := by
  rw [radial_eq_density]
  first | (set_option synthInstance.maxHeartbeats 20000 in infer_instance) | exact Measure.isProbabilityMeasure_map (by first | fun_prop | assumption | (apply Measurable.aemeasurable; solve_by_elim) | (apply Continuous.aemeasurable; solve_by_elim) | (apply MeasureTheory.MeasurePreserving.aemeasurable; solve_by_elim) | (apply MeasureTheory.Measure.QuasiMeasurePreserving.aemeasurable; solve_by_elim) | exact (continuous_eval_const _).aemeasurable | (apply Measurable.aemeasurable; measurability) | measurability)

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Angular_Radial
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.instContinuousMapClassPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Λ: ray integrals, tails and shells
-/

section

open MeasureTheory OAI.NumberTheory.Transcendence.Tensor
open scoped ENNReal

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

lemma ae_pos_ray : ∀ᵐ r ∂rayMeasure, 0 < r :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)

lemma setIntegral_ray {s : Set ℝ} (hs : MeasurableSet s) (hpos : s ⊆ Set.Ioi 0)
    (f : ℝ → ℝ) :
    ∫ r in s, f r ∂rayMeasure = ∫ r in s, (r ^ 2)⁻¹ * f r := by
  rw [rayMeasure, setIntegral_withDensity_eq_setIntegral_toReal_smul (by fun_prop)
    (.of_forall fun _ => ENNReal.ofReal_lt_top) _ hs, Measure.restrict_restrict hs,
    Set.inter_eq_self_of_subset_left hpos]
  simp [ENNReal.toReal_ofReal (inv_nonneg.mpr (sq_nonneg _))]

lemma rayMeasure_Ioi {a : ℝ} (ha : 0 < a) :
    rayMeasure (Set.Ioi a) = ENNReal.ofReal a⁻¹ := by
  have h : rayMeasure.real (Set.Ioi a) = a⁻¹ := by
    have key := setIntegral_ray measurableSet_Ioi (Set.Ioi_subset_Ioi ha.le) (fun _ => 1)
    simp only [mul_one, setIntegral_const, smul_eq_mul] at key
    rw [key]
    convert! integral_Ioi_rpow_of_lt (a := -2) (by norm_num) ha using 1
    · refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      rw [Real.rpow_neg (ha.trans hx).le, Real.rpow_ofNat]
    · norm_num
      rw [Real.rpow_neg ha.le, Real.rpow_one]
  have fin : rayMeasure (Set.Ioi a) ≠ ∞ := by
    intro he
    rw [Measure.real, he, ENNReal.toReal_top] at h
    exact (inv_pos.mpr ha).ne h
  rw [← h, Measure.real, ENNReal.ofReal_toReal fin]

lemma integrable_radial_iff {f : Plane → ℝ} (hf : Measurable f) :
    Integrable f radial ↔
      (∀ᵐ θ ∂angular, Integrable (fun r => f (r • θ)) rayMeasure) ∧
      Integrable (fun θ => ∫ r, ‖f (r • θ)‖ ∂rayMeasure) angular := by
  rw [radial_def, integrable_map_measure hf.aestronglyMeasurable (by fun_prop),
    integrable_prod_iff (by exact (hf.comp (by fun_prop)).aestronglyMeasurable)]
  rfl

lemma integral_radial_aux {f : Plane → ℝ} (hf : Integrable f radial) :
    Integrable (fun θ => ∫ r, f (r • θ) ∂rayMeasure) angular ∧
      (∫ x, f x ∂radial) = ∫ θ, ∫ r, f (r • θ) ∂rayMeasure ∂angular := by
  rw [radial_def] at hf ⊢
  have h := (integrable_map_measure hf.aestronglyMeasurable (by fun_prop)).mp hf
  exact ⟨h.integral_prod_left,
    (integral_map (by fun_prop) hf.aestronglyMeasurable).trans (integral_prod _ h)⟩

lemma integral_radial {f : Plane → ℝ} (hf : Integrable f radial) :
    (∫ x, f x ∂radial) = ∫ θ, ∫ r, f (r • θ) ∂rayMeasure ∂angular :=
  (integral_radial_aux hf).2

lemma setIntegral_Icc_ray {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ r in Set.Icc a b, r ∂rayMeasure = Real.log b - Real.log a := by
  rw [setIntegral_ray measurableSet_Icc (fun r hr => ha.trans_le hr.1)]
  simp_rw [show ∀ r : ℝ, (r ^ 2)⁻¹ * r = r⁻¹ from fun r => by
    by_cases h : r = 0
    · simp [h]
    · field_simp]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    integral_inv_of_pos ha (ha.trans_le hab), Real.log_div (ha.trans_le hab).ne' ha.ne']

lemma integrableOn_Icc_ray {a b : ℝ} (ha : 0 < a) :
    IntegrableOn (fun r => r) (Set.Icc a b) rayMeasure := by
  refine IntegrableOn.of_bound ?_ (by fun_prop) b ?_
  · have : Set.Icc a b ⊆ Set.Ioi (a / 2) := fun _ h => (half_lt_self ha).trans_le h.1
    refine (measure_mono this).trans_lt ?_
    rw [rayMeasure_Ioi (half_pos ha)]
    exact ENNReal.ofReal_lt_top
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    simpa [Real.norm_of_nonneg (ha.le.trans hr.1)] using hr.2

private lemma shell_ray {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {ρ f : Plane → ℝ}
    (hρ : ∀ r : ℝ, 0 < r → ∀ x, ρ (r • x) = r * ρ x)
    (hf : ∀ r : ℝ, 0 < r → ∀ x, f (r • x) = r * f x)
    (hf0 : ∀ x, ρ x ≤ 0 → f x = 0)
    (x : Plane) :
    let g := (ρ ⁻¹' Set.Icc a b).indicator f
    Integrable (fun r => g (r • x)) rayMeasure ∧
      (∫ r, g (r • x) ∂rayMeasure) = (Real.log b - Real.log a) * f x := by
  classical
  intro g
  obtain h | h := le_or_gt (ρ x) 0
  · have he : (fun r => g (r • x)) =ᵐ[rayMeasure] 0 := by
      filter_upwards [ae_pos_ray] with r hr
      simp [g, Set.indicator_apply, hf r hr, hf0 x h]
    refine ⟨(integrable_zero _ _ _).congr he.symm, ?_⟩
    rw [integral_congr_ae he, hf0 x h]
    simp
  · have he : (fun r => g (r • x)) =ᵐ[rayMeasure]
        (Set.Icc (a / ρ x) (b / ρ x)).indicator (fun r => r * f x) := by
      filter_upwards [ae_pos_ray] with r hr
      simp [g, Set.indicator_apply, hρ r hr, hf r hr, div_le_iff₀ h, le_div_iff₀ h]
    constructor
    · refine Integrable.congr ((integrable_indicator_iff measurableSet_Icc).mpr ?_) he.symm
      exact (integrableOn_Icc_ray (div_pos ha h)).mul_const _
    · rw [integral_congr_ae he, integral_indicator measurableSet_Icc,
        integral_mul_const, setIntegral_Icc_ray (div_pos ha h)
          (div_le_div_of_nonneg_right hab h.le),
        Real.log_div (ha.trans_le hab).ne' h.ne', Real.log_div ha.ne' h.ne',
        sub_sub_sub_cancel_right]

/-- Integration on a shell, for degree-one functions.

No positivity lower bound on the gauge is needed. -/
lemma shell_integral_of_integrable {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {ρ f : Plane → ℝ} (mρ : Measurable ρ) (mf : Measurable f) (if' : Integrable f angular)
    (hρ : ∀ r : ℝ, 0 < r → ∀ x, ρ (r • x) = r * ρ x)
    (hf : ∀ r : ℝ, 0 < r → ∀ x, f (r • x) = r * f x)
    (hf0 : ∀ x, ρ x ≤ 0 → f x = 0) :
    IntegrableOn f (ρ ⁻¹' Set.Icc a b) radial ∧
      (∫ x in ρ ⁻¹' Set.Icc a b, f x ∂radial) =
        (Real.log b - Real.log a) * ∫ x, f x ∂angular := by
  let h := shell_ray ha hab hρ hf hf0
  have ms := mρ (measurableSet_Icc (a := a) (b := b))
  have hi : Integrable ((ρ ⁻¹' Set.Icc a b).indicator f) radial := by
    rw [integrable_radial_iff (mf.indicator ms)]
    refine ⟨.of_forall fun x => (h x).1, ?_⟩
    refine (if'.norm.const_mul (Real.log b - Real.log a)).congr (.of_forall fun x => ?_)
    simpa only [norm_indicator_eq_indicator_norm] using (shell_ray ha hab (f := fun x => ‖f x‖) hρ
      (fun r hr x => by rw [hf r hr, norm_mul, Real.norm_of_nonneg hr.le])
      (fun x hx => by rw [hf0 x hx, norm_zero]) x).2.symm
  refine ⟨(integrable_indicator_iff ms).mp hi, ?_⟩
  rw [← integral_indicator ms, integral_radial hi, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun x => (h x).2)

lemma shell_integral {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {ρ f : Plane → ℝ}
    (cρ : Continuous ρ) (cf : Continuous f)
    (hρ : ∀ r : ℝ, 0 < r → ∀ x, ρ (r • x) = r * ρ x)
    (hf : ∀ r : ℝ, 0 < r → ∀ x, f (r • x) = r * f x)
    (hf0 : ∀ x, ρ x ≤ 0 → f x = 0) :
    IntegrableOn f (ρ ⁻¹' Set.Icc a b) radial ∧
      (∫ x in ρ ⁻¹' Set.Icc a b, f x ∂radial) =
        (Real.log b - Real.log a) * ∫ x, f x ∂angular :=
  shell_integral_of_integrable ha hab cρ.measurable cf.measurable cf.integrable_angular hρ hf hf0

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Low_Allowance
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.instContinuousMapClassPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Paying for low sensors on widened bands

The positive profiles are supported in slight enlargements of the frequency
bands. Given a nonnegative homogeneous allowance for all sensors on one low
signal, we can restrict it to these strips. This gives an integrable allowance
with cost equal to the total widened log length times the angular integral.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors.Resolution

open MeasureTheory Real Set Primes
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable (r : Resolution)

/-- A shared allowance (`g`) on the low sensors, obtained from a homogeneous
one (`f`) by summing its restrictions to the widened strips. -/
lemma widen (B : Band) {v : ℝ} (hv : 0 < v) {f : Plane → ℝ} (cf : Continuous f)
    (hf : ∀ s : ℝ, 0 < s → ∀ x, f (s • x) = s * f x)
    (hn : ∀ x, 0 ≤ f x)
    (hz : ∀ x : Plane, x 0 ≤ 0 → f x = 0) :
    ∃ g : Plane → ℝ, (∀ x, 0 ≤ g x) ∧ Integrable g radial ∧
      (∫ x, g x ∂radial) = (B.logLength + B.card * (8 * r.η)) * (∫ x, f x ∂angular) ∧
      (∀ (j : r.Index B) (x : Plane), 0 ≤ (r.tent hv j).W (x 0) → f x ≤ g x) := by
  let horiz (x : Plane) := x 0
  let strip (I : ℝ × ℝ) :=
    horiz ⁻¹' Icc (exp (log I.1 - 4 * r.η)) (exp (log I.2 + 4 * r.η))
  let term I := (strip I).indicator f
  have ch : Continuous horiz := by unfold horiz; fun_prop
  have key (I) (hI : I ∈ B.intervals) :
      Integrable (term I) radial ∧
      (∫ x, term I x ∂radial) =
        (log I.2 - log I.1 + 8 * r.η) * (∫ x, f x ∂angular) := by
    have hms : MeasurableSet (strip I) := ch.measurable measurableSet_Icc
    unfold term strip
    rw [integrable_indicator_iff hms, integral_indicator hms]
    have hle : exp (log I.1 - 4 * r.η) ≤ exp (log I.2 + 4 * r.η) :=
      exp_le_exp.mpr (by linarith [log_le_log (B.pos I hI) (B.lt I hI).le, r.pos])
    obtain ⟨hi, he⟩ := shell_integral (exp_pos _) hle ch cf (fun _ _ _ => rfl) hf hz
    refine ⟨hi, he.trans ?_⟩
    rw [log_exp, log_exp]
    ring
  have hnn (x : Plane) (I) (_ : I ∈ B.intervals) : 0 ≤ term I x :=
    indicator_nonneg (fun x _ => hn x) _
  have hi := fun I hi => (key I hi).1
  refine ⟨fun x => ∑ I ∈ B.intervals, term I x, fun x => Finset.sum_nonneg (hnn x),
    integrable_finsetSum _ hi, ?_, ?_⟩
  · rw [integral_finsetSum _ hi, Finset.sum_congr rfl (fun I hi => (key I hi).2),
      ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    rfl
  · intro j x hx
    obtain ⟨hs, y, hy, hd⟩ := r.support hv j hx
    obtain ⟨I, hI, hlo, hhi⟩ := B.mem_carrier.mp hy
    have hm : x ∈ strip I := by
      obtain ⟨h₁, h₂⟩ := abs_le.mp hd
      constructor
      · exact (le_log_iff_exp_le hs).mp (by linarith [log_le_log (B.pos I hI) hlo])
      · exact (log_le_iff_le_exp hs).mp (by linarith [log_le_log (B.pos_of_mem hy) hhi])
    calc
      _ = term I x := (indicator_of_mem hm f).symm
      _ ≤ _ := Finset.single_le_sum (hnn x) hI

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors.Resolution
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Angular_Gaussian
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.instContinuousMapClassPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

open MeasureTheory ProbabilityTheory OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace
open Real

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

private lemma gaussian_density :
    stdGaussian Plane =
      volume.withDensity (fun x => ENNReal.ofReal (exp (-(1 / 2) * ‖x‖ ^ 2) / (2 * π))) := by
  let ν : Measure Plane :=
    volume.withDensity (fun x => ENNReal.ofReal (exp (-(1 / 2) * ‖x‖ ^ 2) / (2 * π)))
  have key (t : Plane) : charFun ν t = Complex.exp (- (‖t‖ : ℂ) ^ 2 / 2) := by
    rw [charFun_apply, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (.of_forall (fun x => ENNReal.ofReal_lt_top))]
    calc
      _ = ∫ x : Plane, Complex.exp (-(1 / 2) * (‖x‖ : ℂ) ^ 2 + Complex.I * ⟪t, x⟫) / (2 * π) := by
        refine integral_congr_ae (.of_forall fun x => ?_)
        dsimp only
        rw [ENNReal.toReal_ofReal (by positivity), Complex.real_smul, real_inner_comm t,
          Complex.exp_add, mul_comm Complex.I]
        push_cast
        ring
      _ = _ := by
        rw [integral_div, GaussianFourier.integral_cexp_neg_mul_sq_norm_add (by norm_num)]
        norm_num [Plane]
        field_simp
  have : IsFiniteMeasure ν := by
    constructor
    by_contra! h
    have : ν Set.univ = ⊤ := top_unique h
    simpa [charFun_apply, Measure.real, this] using key 0
  exact Measure.ext_of_charFun (ν := ν) (funext fun t => by rw [key, charFun_stdGaussian])

private lemma gamma_integral :
    (∫ x : ℝ in Set.Ioi 0, x ^ 2 * exp (-(1 / 2) * x ^ 2)) = √(2 * π) / 2 := by
  have h := integral_rpow_mul_exp_neg_mul_rpow
    (p := 2) (q := 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  rw [neg_div, show ((2 : ℝ) + 1) / 2 = 1 / 2 + 1 by norm_num,
    rpow_neg (by norm_num), rpow_add (by norm_num), rpow_one,
    ← sqrt_eq_rpow, sqrt_div (by norm_num), sqrt_one, Gamma_add_one (by norm_num),
    Gamma_one_half_eq] at h
  norm_num only [rpow_ofNat] at h
  rw [h, sqrt_mul (by norm_num)]
  field_simp

lemma gaussian_mul_integral_eq_angular {f : Plane → ℝ} (hf : Measurable f)
    (hom : ∀ t : ℝ, 0 < t → ∀ x, f (t • x) = t * f x) :
    √(2 * π) * ∫ x, f x ∂stdGaussian Plane = ∫ x, f x ∂angular := by
  let h (r : ℝ) := r * exp (-(1 / 2) * r ^ 2) / π
  let ν := (volume.restrict (Set.Ioi 0)).withDensity (fun r => ENNReal.ofReal (h r))
  have hν : ∀ᵐ r ∂ν, 0 < r :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)
  rw [gaussian_density, polar_density (g := fun r => exp (-(1 / 2) * r ^ 2) / (2 * π))
    (h := h) (by fun_prop) (by unfold h; fun_prop)
    (by intro r _; unfold h; ring),
    integral_map (by fun_prop) hf.aestronglyMeasurable]
  have aep : ∀ᵐ x ∂angular.prod ν, f (x.2 • x.1) = f x.1 * x.2 :=
    (Measure.quasiMeasurePreserving_snd.ae hν).mono fun x hx => (hom _ hx _).trans (mul_comm ..)
  have hrad : ∫ r, r ∂ν = √(2 * π) / 2 / π := by
    rw [integral_withDensity_eq_integral_toReal_smul (by unfold h; fun_prop)
      (.of_forall fun _ => ENNReal.ofReal_lt_top), ← gamma_integral, ← integral_div]
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => ?_
    dsimp [h]
    rw [ENNReal.toReal_ofReal (by positivity)]
    ring
  rw [integral_congr_ae aep, integral_prod_mul f (fun x => x), hrad]
  field_simp
  rw [sq_sqrt (by positivity)]

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Angular_Width
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.instContinuousMapClassPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Width formula and normalization
-/

section

open MeasureTheory OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

/-- Spherical formula for the Gaussian width. -/
lemma width_eq_angular {s : Finset Plane} (hs : s.Nonempty) :
    Flat.width s = ∫ x, s.sup' hs (fun v => ⟪v, x⟫) ∂angular := by
  rw [Flat.Cap.width_eq]
  simp only [Flat.Cap.support, dite_eq_left hs]
  refine gaussian_mul_integral_eq_angular
    (Continuous.finset_sup'_apply hs (fun _ _ => continuous_const.inner continuous_id)).measurable
    fun t ht x => ?_
  simp only [real_inner_smul_right]
  exact (Finset.apply_sup'_eq_sup'_comp hs (t * ·) (fun a b => mul_max_of_nonneg _ _ ht.le)
    (f := fun v => ⟪v, x⟫)).symm

lemma integral_posPart_inner_angular (v : Plane) :
    ∫ x, max ⟪v, x⟫ 0 ∂angular = ‖v‖ := by
  classical
  have h := width_eq_angular (s := {v, 0}) (Finset.insert_nonempty _ _)
  rw [Flat.Cap.width_pair] at h
  simpa [Finset.sup'_insert (Finset.singleton_nonempty _)] using h.symm

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_Geometry_Axis
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.instContinuousMapClassPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instSigmaFinitePlaneRadial _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false


section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace

lemma plane_norm_sq (x : Plane) : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  simpa [real_inner_self_eq_norm_sq, ← sq] using plane_inner x x

@[simp] lemma norm_axis : ‖axis‖ = 1 := by
  have h : ‖axis‖ ^ 2 = 1 := by rw [plane_norm_sq]; simp
  nlinarith [norm_nonneg axis]

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Comparison_LowSignal
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instSigmaFinitePlaneRadial _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Low signals of the finite comparison

* `Low Q E`: one low signal and its data (apart from the centered label tensor).
* `V.withLows lows`: add residue copies (`V` and such extensions are used as
  **centered** labels, as in `p.center`).
* `charge lows`: the nominal price increase.
* `LowOK V n lows M B`: holdings, angular budget per lane ≤ M, size bounds B.

Relative to "Height and angular budgets":

* We ask for polynomial (rather than QP) bounds, but only on the
  quantities needed.
* We use a weighted angular budget (twice destination depth, normalized
  here by the undoubled depth). This also suffices: on the set where
  the unweighted angular integral at e.g. factor 1.5 is charged,
  this weight dominates half the horizontal coordinate.
* We allow holding in the convex-deterministic closure.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Primes MeasureTheory

variable {K : Type} [Field K] [NumberField K]

variable {Q : DigitPrime K} {E ι : Type}

namespace Low

variable (a : Low Q E) {E' : Type} (f : E' → E)

lemma budget_nonneg : 0 ≤ a.budget :=
  mul_nonneg
    (div_nonneg (add_nonneg zero_le_one a.h_nonneg) a.s_pos.le)
    (div_nonneg (integral_nonneg (fun _ => le_max_right ..)) a.v_pos.le)

end Low

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Low_Accounts
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_toPL _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.equiv_mk _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.red_β _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.res_repOne _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.res_α _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_neg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_smul _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Band.card_div _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Band.card_single _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.TagTest.project_l _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.TagTest.project_toCoreTest _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_append _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_cons _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_nil _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Low sensor accounts

Envelope allowances for two comparisons, per low signal:

* Cost of installing its sensors (`install`).
* Loss from lowering all its sensors at once (`lower`), used to bound
  archimedean expenses. This uses the angular budget.

We also bound the entropy error per low signal.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors.Resolution

open MeasureTheory Real
open OAI.NumberTheory.Transcendence.Tensor (Plane)

/-! ### Excess over cell support -/

section
variable (C : Cell) (u : ℝ)

private lemma excess_nonneg (P : Plane) : 0 ≤ excess C u P :=
  le_max_right _ _

private lemma excess_homog (s : ℝ) (hs : 0 < s) (P : Plane) :
    excess C u (s • P) = s * excess C u P := by
  rw [excess, excess, PiLp.smul_apply, smul_eq_mul, C.homog_support s hs.le,
    mul_max_of_nonneg _ _ hs.le, mul_zero, mul_sub, mul_left_comm u]

private lemma excess_continuous : Continuous (excess C u) := by
  unfold excess; fun_prop

private lemma mass_nonneg : 0 ≤ mass C u :=
  integral_nonneg (excess_nonneg C u)

private lemma mass_zero : mass C 0 = 0 := by
  have : excess C 0 = fun _ => 0 := by
    ext P
    rw [excess, zero_mul]
    exact max_eq_right (sub_nonpos.mpr (C.support_nonneg_apply P))
  rw [mass, this, integral_zero]

private lemma mass_add {c : ℝ} (hc : 0 ≤ c) :
    mass C (u + c) ≤ mass C u + c := by
  have hi v := (excess_continuous C v).integrable_angular
  have hf : Integrable (fun P : Plane => c * max (P 0) 0) angular :=
    Continuous.integrable_angular (by fun_prop)
  calc
    _ ≤ ∫ P, excess C u P + c * max (P 0) 0 ∂angular := by
      refine integral_mono (hi _) ((hi u).add hf) (fun P => ?_)
      rw [excess, add_mul, add_sub_right_comm]
      exact max_le (add_le_add (le_max_left _ _)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hc))
        (add_nonneg (excess_nonneg ..) (mul_nonneg hc (le_max_right _ _)))
    _ = _ := by
      have hz : ∫ P : Plane, max (P 0) 0 ∂angular = 1 := by
        simpa using integral_posPart_inner_angular axis
      rw [integral_add (hi u) hf, integral_const_mul, hz, mul_one, mass]

private lemma mass_le (hu : 0 ≤ u) : mass C u ≤ u := by
  simpa only [zero_add, mass_zero] using mass_add C 0 hu
end

/-! ### Restricting to widened bands -/

variable {K : Type} [Field K] [NumberField K]
variable {Q : DigitPrime K} {E : Type} (r : Resolution) (a : Low Q E)
variable {B b : ℝ}

private lemma length_add_nonneg (hB : 0 ≤ B) :
    0 ≤ log Q.q + B * (8 * r.η) := by
  refine add_nonneg (log_nonneg ?_) ?_
  · exact_mod_cast Q.prime_q.one_lt.le
  · have := r.pos; positivity

private lemma allowance {u : ℝ} (hu : 0 ≤ u) (hcard : a.S.card ≤ B) :
    ∃ g : Plane → ℝ, (∀ P, 0 ≤ g P) ∧ Integrable g radial ∧
      (∫ P, g P ∂radial) ≤ (log Q.q + B * (8 * r.η)) * mass a.cell u ∧
      ∀ (j : r.Index a.S) (P : Plane), 0 ≤ (r.tent a.v_pos j).W (P 0) →
        u * P 0 - a.cell.support P ≤ g P := by
  have hz : ∀ P : Plane, P 0 ≤ 0 → excess a.cell u P = 0 :=
    fun P h => max_eq_right (sub_nonpos.mpr
      ((mul_nonpos_of_nonneg_of_nonpos hu h).trans (a.cell.support_nonneg_apply P)))
  obtain ⟨g, hg, hi, he, h⟩ := r.widen a.S a.v_pos (excess_continuous ..) (excess_homog _ _)
    (excess_nonneg _ _) hz
  refine ⟨g, hg, hi, ?_, fun j P hp => (le_max_left _ _).trans (h j P hp)⟩
  rw [he, a.fundamental.length]
  refine mul_le_mul_of_nonneg_right ?_ (mass_nonneg a.cell u)
  have := r.pos
  gcongr

/-! ### Installation cost -/

/-- Allowance above support for installing all low sensors on this signal. -/
lemma install (ht : r.Tuned (log Q.q) B b)
    (hcard : a.S.card ≤ B) (hv : a.v ≤ B) :
    ∃ g : Plane → ℝ, (∀ P, 0 ≤ g P) ∧ Integrable g radial ∧
      (∫ P, g P ∂radial) ≤ a.charge + 1 / B ∧
      ∀ (j : r.Index a.S) (P : Plane),
        (r.tent a.v_pos j).W (P 0) ≤ a.cell.support P + g P := by
  have hη := r.pos
  have hp := a.v_pos
  have hB := ht.bound_pos
  have hu : 0 ≤ (1 + 4 * r.η) * a.v := by positivity
  obtain ⟨g, hg, hi, he, h⟩ := r.allowance a hu hcard
  refine ⟨g, hg, hi, he.trans ?_, ?_⟩
  · -- Replacing the widened bands and slopes costs ≤ 1/B
    have hm : mass a.cell ((1 + 4 * r.η) * a.v) ≤ mass a.cell a.v + 4 * r.η * B := by
      rw [add_mul, one_mul]
      refine (mass_add a.cell a.v (by positivity)).trans ?_
      gcongr
    let D := B * (8 * r.η)
    calc
      _ ≤ (log Q.q + D) * (mass a.cell a.v + 4 * r.η * B) :=
        mul_le_mul_of_nonneg_left hm (r.length_add_nonneg hB.le)
      _ = a.charge + ((log Q.q + D) * (4 * r.η * B) + D * mass a.cell a.v) := by
        change _ = log Q.q * mass a.cell a.v + _
        ring
      _ ≤ _ := add_le_add_right
        ((add_le_add_right (mul_le_mul_of_nonneg_left ((mass_le _ _ hp.le).trans hv)
          (show 0 ≤ D by unfold D; positivity)) _).trans ht.cost_error) _
  · intro j P
    rcases le_total ((r.tent a.v_pos j).W (P 0)) 0 with hz | hz
    · exact hz.trans (add_nonneg (a.cell.support_nonneg_apply P) (hg P))
    · exact (r.ceiling _ j _).trans (sub_le_iff_le_add'.mp (h j P hz))

/-! ### Paying for a joint intercept shift -/

lemma low_validCut (j : r.Index a.S) :
    (r.tent a.v_pos j).ValidCut (a.s / 2) :=
  r.validCut _ a.s_pos (fun _ => a.s_le) j

/-- If one sensor exceeds support, the excess density at twice the destination
depth has a uniform lower bound there. -/
private lemma double {j : r.Index a.S} {P : Plane}
    (h : a.cell.support P < (r.tent a.v_pos j).W (P 0)) :
    a.s * a.v ≤ 4 * (2 * a.v * P 0 - a.cell.support P) := by
  have h0 := (a.cell.support_nonneg_apply P).trans_lt h
  have hx := lt_of_not_ge fun hx => h0.not_ge ((r.low_validCut a j).nonpos hx)
  have hp := a.v_pos
  have hp' := (half_pos a.s_pos).trans hx
  have hsup : a.cell.support P ≤ 3 / 2 * a.v * P 0 := by
    refine h.le.trans ((r.ceiling _ j _).trans ?_)
    gcongr
    exact r.factor_le
  linarith only [hsup, mul_le_mul_of_nonneg_left hx.le hp.le]

/-- Lost-depth allowance over support and lowered sensors. -/
lemma lower (ht : r.Tuned (log Q.q) B b)
    (hcard : a.S.card ≤ B) {α : ℝ} (hα : 0 ≤ α) :
    ∃ g : Plane → ℝ, (∀ P, 0 ≤ g P) ∧ Integrable g radial ∧
      (∫ P, g P ∂radial) ≤ α * b ^ 2 * a.budget ∧
      ∀ (j : r.Index a.S) (P : Plane),
        (r.tent a.v_pos j).W (P 0) ≤ max (a.cell.support P)
          (((r.tent a.v_pos j).lower (α * (a.h + 3 * b))).W (P 0)) + g P := by
  have hv := a.v_pos
  have hs := a.s_pos
  have hh := a.h_nonneg
  have hb : 0 ≤ b := by linarith only [ht.large]
  let δ := α * (a.h + 3 * b)
  let w := δ * 4 / (a.s * a.v)
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hw : 0 ≤ w := by unfold w; positivity
  obtain ⟨f, hf, hi, he, h⟩ := r.allowance a (show 0 ≤ 2 * a.v by positivity) hcard
  have hn (P) := mul_nonneg hw (hf P)
  refine ⟨fun P => w * f P, hn, hi.const_mul w, ?_, ?_⟩
  · -- Factoring to match the budget
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left he hw).trans ?_
    let M := mass a.cell (2 * a.v)
    let L := log Q.q + B * (8 * r.η)
    have hM : 0 ≤ M := mass_nonneg ..
    have hL : 0 ≤ L := r.length_add_nonneg ht.bound_pos.le
    have hh' : a.h + 3 * b ≤ 3 * b * (1 + a.h) := by nlinarith only [ht.large, hh]
    calc
      _ ≤ (α * (3 * b * (1 + a.h)) * 4 / (a.s * a.v)) * (L * M) := by
        change (_ * _ * 4 / _) * (L * M) ≤ _
        gcongr
      _ = α * (b * (L * 12)) * a.budget := by
        change _ = _ * ((1 + a.h) / a.s * (M / a.v))
        ring
      _ ≤ _ := by
        rw [sq]
        have := a.budget_nonneg
        gcongr
        exact ht.length
  · intro j P
    rcases lt_or_ge (a.cell.support P) ((r.tent a.v_pos j).W (P 0)) with hsup | hsup
    · have hd : a.s * a.v ≤ 4 * f P :=
        (r.double a hsup).trans (mul_le_mul_of_nonneg_left
          (h j P ((a.cell.support_nonneg_apply P).trans hsup.le)) (by norm_num))
      refine le_trans ?_ (add_le_add_left (le_max_right _ _) _)
      rw [Tent.W_lower, max_eq_left hδ]
      rw [← sub_le_iff_le_add', sub_sub_cancel]
      change δ ≤ δ * 4 / (a.s * a.v) * f P
      rw [div_mul_eq_mul_div, mul_assoc]
      exact (le_div_iff₀ (mul_pos hs hv)).mpr (mul_le_mul_of_nonneg_left hd hδ)
    · exact le_add_of_le_of_nonneg (hsup.trans (le_max_left _ _)) (hn P)

/-! ### Entropy error -/

lemma entropy (ht : r.Tuned (log Q.q) B b)
    (hcard : a.S.card ≤ B) (hs : a.s⁻¹ ≤ B) :
    4 * (∑ _ : r.Index a.S, exp (-(3 * b)) / (a.s / 2)) ≤ 1 / B := by
  have hc : Fintype.card (r.Index a.S) ≤ log Q.q / r.η ^ 2 + B := by
    rw [← a.fundamental.length]
    exact (r.index_card_le a.S).trans (add_le_add_right hcard _)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    div_eq_mul_inv, inv_div, div_eq_mul_inv, ← mul_assoc]
  refine le_trans ?_ ht.entropy
  have := a.s_pos
  have : 0 ≤ log Q.q / r.η ^ 2 + B := (Nat.cast_nonneg _).trans hc
  gcongr

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors.Resolution
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Low_Reach
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.equiv_mk _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.red_β _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.res_repOne _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.res_α _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Band.carrier_single _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.TagTest.project_l _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.TagTest.project_toCoreTest
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reach of installed low sensors

`Reaches` expresses coverage of a neighborhood of the low signal's band.
This will be used both to extract low residue copies and to apply the tag
test at eligible places.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open Filter Real NumberField

/-- At sufficiently large scales, a covering band is reached by dividing
by a natural (rather than integer) power. -/
lemma Primes.Band.Covers.eventually {B : Primes.Band} {q : ℝ} (h : B.Covers q) (hq : 1 ≤ q) :
    ∀ᶠ x in atTop, ∃ n : ℕ, x / q ^ n ∈ B.carrier := by
  obtain ⟨c, hc⟩ := B.isCompact.bddAbove
  filter_upwards [eventually_gt_atTop c, eventually_gt_atTop 0] with x hx hx'
  obtain ⟨n, hn⟩ := h x hx'
  cases n with
  | ofNat n =>
    have hm : x ≤ x * q ^ n := le_mul_of_one_le_right hx'.le (one_le_pow₀ hq)
    exact False.elim (hx.not_ge (hm.trans (hc hn)))
  | negSucc n =>
    exact ⟨n + 1, by rw [div_eq_mul_inv]; exact hn⟩

namespace Activation.LowSensors

variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K} {E ι : Type}

variable {S T : Sensors (𝓞 K) E} {a : Low Q E} {ρ : ℝ}

lemma Reaches.mono (h : Reaches S a ρ)
    (hST : ∀ ⦃z t⦄, S.Has z t → T.Has z t) : Reaches T a ρ := by
  intro x hx y hy hd
  obtain ⟨t, ht, hw⟩ := h x hx y hy hd
  exact ⟨t, hST ht, hw⟩

lemma Reaches.covers (h : Reaches S a ρ) (hρ : 0 ≤ ρ) : S.Covers a.x Q.q a.v := by
  have hq : (1 : ℝ) ≤ Q.q := by exact_mod_cast Q.prime_q.one_lt.le
  filter_upwards [a.fundamental.covers.eventually hq] with x hx
  obtain ⟨n, hn⟩ := hx
  exact ⟨n, h _ hn _ (a.S.pos_of_mem hn) (by simpa using hρ)⟩

namespace Resolution

variable (r : Resolution) [Fintype ι] (lows : ι → Low Q E)

lemma reaches (i : ι) : Reaches (r.sensors lows) (lows i) (r.η ^ 2) := by
  intro x hx y hy hd
  obtain ⟨j, hj⟩ := r.reach (lows i).v_pos hx hy hd
  exact ⟨_, ⟨⟨i, j⟩, rfl, rfl⟩, hj⟩

end Resolution
end Activation.LowSensors
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Mask_Defs
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Normalized pressure of a mask family
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

namespace Bose

variable {R K L X α : Type} [CommRing R] [Field K] [Finite L] [Finite X]

lemma normPress_eq [Fintype α] (T : Bose R L X) (P : Pricing R K) (t : ℝ)
    (M : α → Mask) (z : α → Signal R L X) (w : BoseWeight K L X) :
    T.normPress P t M z w =
      (T.masks M z).press P t (BoseWeight.rename Sum.inl w) -
        (↑(∑ i, (M i).dummy t) : EReal) := by
  rw [normPress, finsum_eq_sum_of_fintype]

end Bose
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Bose_Universal
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_finite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_nonempty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Universal properties of Bose system constructions

Embeddings out of a system extended by new rows or taps are specified
simply by exhibiting an embedding of the old system and the corresponding
rows or taps in the target system.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

variable {R L X Y Z J : Type} [CommRing R] [Finite J]
  {T : Bose R L X} {U : Bose R L Y}

lemma addRows_embeds_iff {r : Z → Pair} {e : X ⊕ Z → Y} (he : Function.Injective e) :
    (T.addRows r).Embeds U e ↔
      T.Embeds U (e ∘ Sum.inl) ∧ ∀ z, U.row (e (.inr z)) = r z :=
  ⟨fun h => ⟨(T.embeds_addRows r).trans h, fun z => h.row (.inr z)⟩,
    fun h => h.1.addRows he h.2⟩

lemma addTaps_embeds_iff {b : J → Pair} {z : J → Signal R L X} {e : X → Y} :
    (T.addTaps b z).Embeds U e ↔
      T.Embeds U e ∧ ∀ j, U.Taps (Signal.rename e (z j)) (b j) :=
  ⟨fun h => ⟨(T.embeds_addTaps b z).trans h, fun j => h.tap (.inr j)⟩,
    fun h => h.1.addTaps h.2⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Bose_Yoneda
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.powers_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pricing.adjust_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A reindexing shortcut for pressure

One often wants to show two systems, presented somewhat differently,
are isomorphic and so have the same pressure. Instead of chasing
explicit isomorphisms on the tap indices or constructing embeddings
each way, it is convenient to do this by a Yoneda trick, comparing
existence of embeddings into arbitrary other systems.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.LawAt

variable {R K L X Y : Type} [CommRing R] [Field K] [Finite L] [Finite X] [Finite Y]
  {P : Pricing R K} {t : ℝ} (law : LawAt P t)
  {T : Bose R L X} {U : Bose R L Y}

include law

/-- Two Bose systems have equal pressure if existence of embeddings
to arbitrary other systems is equivalent, over a fixed row equivalence
carrying one weight to the other. -/
lemma press_yoneda {w : BoseWeight K L X} {v : BoseWeight K L Y}
    (e : X ≃ Y) (hw : BoseWeight.rename e w = v)
    (h : ∀ {Z : Type} [Finite Z] (V : Bose R L Z) (f : Y → Z), Function.Injective f →
      (T.Embeds V (f ∘ e) ↔ U.Embeds V f)) :
    T.press P t w = U.press P t v := by
  subst v
  apply le_antisymm
  · exact law.press_mono ((h U id Function.injective_id).mpr (.refl _)) w
  · have ht : U.Embeds T e.symm := (h T e.symm e.symm.injective).mp (by
      simpa using Embeds.refl T)
    simpa [BoseWeight.rename_rename] using law.press_mono ht (BoseWeight.rename e w)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.LawAt
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Mask_Embedding
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_finite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_nonempty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.powers_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.lin_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.lin_unit _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Applied masks and their universal property

The predicate `M.Applied T j z` expresses that the system `T` has the
rows and taps associated to applying mask `M` to signal `z`, with
rows indexed by `j`. In this file we use it to characterize embeddings
out of `T.mask M z` or `T.masks M z`.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable {R L X Z α : Type} [CommRing R] [Finite α]

namespace Mask

variable (M : Mask)

lemma rename_share (f : X → Z) (j : M.Y → X) (z : Signal R L X) (c : Option M.Y) :
    Signal.rename f (M.share j z c) = M.share (f ∘ j) (Signal.rename f z) c := by
  cases c <;> simp

lemma rename_tapSig (f : X → Z) (j : M.Y → X) (z : Signal R L X) (i : M.Tap) :
    Signal.rename f (M.tapSig j z i) = M.tapSig (f ∘ j) (Signal.rename f z) i := by
  cases i
  · exact M.rename_share f j z none
  · exact Signal.rename_var f _

namespace Applied

variable {M} {T : Bose R L X} {j : M.Y → X} {z : Signal R L X} (h : M.Applied T j z)

include h

lemma head (i : M.I) : T.Taps (M.share j z none) (M.head i) :=
  h.tap (.inl i)

lemma side (y : M.Y) (i : M.J y) : T.Taps (Signal.var (j y)) (M.side y i) :=
  h.tap (.inr ⟨y, i⟩)

lemma sideFacet (y : M.Y) (i : Option (M.J y)) :
    T.Taps (Signal.var (j y)) (M.sideFacet y i) := by
  cases i with
  | none => rw [sideFacet_none, ← h.row]; exact .row _
  | some i => exact h.side y i

end Applied
end Mask

namespace Bose

lemma mask_embeds_iff
    {T : Bose R L X} {U : Bose R L Z} {M : Mask} {z : Signal R L X} {f : X ⊕ M.Y → Z}
    (hf : Function.Injective f) :
    (T.mask M z).Embeds U f ↔
      T.Embeds U (f ∘ Sum.inl) ∧
      M.Applied U (f ∘ Sum.inr) (Signal.rename (f ∘ Sum.inl) z) := by
  simp only [mask, addTaps_embeds_iff, addRows_embeds_iff hf, Mask.rename_tapSig,
    Signal.rename_rename, and_assoc]
  exact and_congr_right' ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.row, h.tap⟩⟩

lemma masks_embeds_iff
    {T : Bose R L X} {U : Bose R L Z} {M : α → Mask} {z : α → Signal R L X}
    {f : X ⊕ (Σ i, (M i).Y) → Z} (hf : Function.Injective f) :
    (T.masks M z).Embeds U f ↔
      T.Embeds U (f ∘ Sum.inl) ∧
      ∀ i, (M i).Applied U (fun y => f (.inr ⟨i, y⟩)) (Signal.rename (f ∘ Sum.inl) (z i)) := by
  simp only [masks, addTaps_embeds_iff, addRows_embeds_iff hf, Mask.rename_tapSig,
    Signal.rename_rename, and_assoc, Sigma.forall, ← forall_and]
  exact and_congr_right' (forall_congr' fun i => ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.row, h.tap⟩⟩)

variable (T : Bose R L X)

lemma embeds_mask (M : Mask) (z : Signal R L X) :
    T.Embeds (T.mask M z) Sum.inl :=
  ((mask_embeds_iff Function.injective_id).mp (.refl _)).1

lemma applied_mask (M : Mask) (z : Signal R L X) :
    M.Applied (T.mask M z) Sum.inr (Signal.rename Sum.inl z) :=
  ((mask_embeds_iff Function.injective_id).mp (.refl _)).2

lemma applied_masks (M : α → Mask) (z : α → Signal R L X) (i : α) :
    (M i).Applied (T.masks M z) (fun y => Sum.inr ⟨i, y⟩) (Signal.rename Sum.inl (z i)) :=
  ((masks_embeds_iff Function.injective_id).mp (.refl _)).2 i

end Bose
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Mask_Reindex
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reordering mask applications

Equalities on pressure including in the presence of a weight,
using the Yoneda trick and the universal property of mask application.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

private lemma sub_sum (a : EReal) (b c : ℝ) : a - (↑(b + c) : EReal) = a - c - b := by
  rw [sub_eq_add_neg, ← EReal.coe_neg, neg_add_rev, EReal.coe_add, ← add_assoc]
  rfl

section

variable {R K L X α β : Type} [CommRing R] [Field K]
  [Finite L] [Finite X] [Finite α] [Finite β]
  [Law] (T : Bose R L X) (P : Pricing R K) {t : ℝ} (ht : 0 < t) (w : BoseWeight K L X)

include ht

lemma press_masks_empty [IsEmpty α] (M : α → Mask) (x : α → Signal R L X) :
    (T.masks M x).press P t (BoseWeight.rename Sum.inl w) = T.press P t w := by
  let e := Equiv.sumEmpty X (Σ i, (M i).Y)
  apply (Law.at_scale P ht).press_yoneda e
  · rw [BoseWeight.rename_rename]
    exact BoseWeight.rename_id w
  · intro Z _ V f hf
    rw [masks_embeds_iff (hf.comp e.injective)]
    exact ⟨And.left, fun h => ⟨h, isEmptyElim⟩⟩

lemma normPress_empty [IsEmpty α] (M : α → Mask) (x : α → Signal R L X) :
    T.normPress P t M x w = T.press P t w := by
  rw [normPress, finsum_of_isEmpty, EReal.coe_zero, sub_zero, press_masks_empty _ _ ht]

/-- Normalized pressure is invariant under reindexing masks. -/
lemma normPress_equiv (e : α ≃ β)
    {M : α → Mask} {x : α → Signal R L X} {N : β → Mask} {y : β → Signal R L X}
    (hM : ∀ i, M i = N (e i)) (hx : ∀ i, x i = y (e i)) :
    T.normPress P t M x w = T.normPress P t N y w := by
  obtain rfl : M = (fun i => N (e i)) := funext hM
  obtain rfl : x = y ∘ e := funext hx
  unfold normPress
  congr 1
  · let d := Equiv.sumCongr (.refl X) (Equiv.sigmaCongrLeft (β := fun i => (N i).Y) e)
    apply (Law.at_scale P ht).press_yoneda d
    · rw [BoseWeight.rename_rename]; rfl
    · intro Z _ V f hf
      rw [masks_embeds_iff (hf.comp d.injective), masks_embeds_iff hf]
      rw [e.surjective.forall]
      rfl
  · exact congrArg _ (finsum_comp_equiv e (f := fun i => (N i).dummy t))

/-- Compute family pressure recursively, peeling off one mask. -/
lemma normPress_option (M : Option α → Mask) (x : Option α → Signal R L X) :
    T.normPress P t M x w =
      (T.mask (M none) (x none)).normPress P t
        (fun i => M (some i)) (fun i => Signal.rename Sum.inl (x (some i)))
        (BoseWeight.rename Sum.inl w) -
      (↑((M none).dummy t) : EReal) := by
  let := Fintype.ofFinite α
  rw [normPress_eq, Fintype.sum_option, sub_sum, normPress_eq]
  congr 2
  let e := (Equiv.sumCongr (.refl X) (sigmaOption (fun i => (M i).Y))).trans
    (.symm (.sumAssoc _ _ _))
  apply (Law.at_scale P ht).press_yoneda e
  · rw [BoseWeight.rename_rename, BoseWeight.rename_rename]; rfl
  · intro Z _ V f hf
    rw [masks_embeds_iff (hf.comp e.injective), masks_embeds_iff hf,
      mask_embeds_iff (hf.comp Sum.inl_injective)]
    simp only [Option.forall, Signal.rename_rename, and_assoc]
    rfl

lemma normPress_split (M : α → Mask) (x : α → Signal R L X) (i : α) :
    T.normPress P t M x w =
      (T.mask (M i) (x i)).normPress P t
        (fun j : {j // j ≠ i} => M j) (fun j => Signal.rename Sum.inl (x j))
        (BoseWeight.rename Sum.inl w) -
      (↑((M i).dummy t) : EReal) := by
  classical
  let e := Equiv.optionSubtypeNe i
  rw [← T.normPress_equiv P ht w e (M := M ∘ e) (x := x ∘ e) (fun _ => rfl) (fun _ => rfl)]
  exact T.normPress_option P ht w (M ∘ e) (x ∘ e)

/-- Two families can be applied in either order (all inputs
signals in the original system). -/
lemma press_masks_masks_comm
    (M : α → Mask) (x : α → Signal R L X) (N : β → Mask) (y : β → Signal R L X) :
    ((T.masks M x).masks N (fun j => Signal.rename Sum.inl (y j))).press P t
        (BoseWeight.rename Sum.inl (BoseWeight.rename Sum.inl w)) =
      ((T.masks N y).masks M (fun i => Signal.rename Sum.inl (x i))).press P t
        (BoseWeight.rename Sum.inl (BoseWeight.rename Sum.inl w)) := by
  let e := swapRight X (Σ i, (M i).Y) (Σ j, (N j).Y)
  apply (Law.at_scale P ht).press_yoneda e
  · simp only [BoseWeight.rename_rename]
    rfl
  · intro Z _ V f hf
    have h := hf.comp e.injective
    rw [masks_embeds_iff h, masks_embeds_iff (h.comp Sum.inl_injective),
      masks_embeds_iff hf, masks_embeds_iff (hf.comp Sum.inl_injective)]
    simp only [Signal.rename_rename, and_assoc]
    exact and_congr_right' and_comm

lemma press_masks_mask_comm
    (M : α → Mask) (x : α → Signal R L X) (N : Mask) (y : Signal R L X) :
    ((T.masks M x).mask N (Signal.rename Sum.inl y)).press P t
        (BoseWeight.rename Sum.inl (BoseWeight.rename Sum.inl w)) =
      ((T.mask N y).masks M (fun i => Signal.rename Sum.inl (x i))).press P t
        (BoseWeight.rename Sum.inl (BoseWeight.rename Sum.inl w)) := by
  let e := swapRight X (Σ i, (M i).Y) N.Y
  apply (Law.at_scale P ht).press_yoneda e
  · simp only [BoseWeight.rename_rename]
    rfl
  · intro Z _ V f hf
    have h := hf.comp e.injective
    rw [mask_embeds_iff h, masks_embeds_iff (h.comp Sum.inl_injective),
      masks_embeds_iff hf, mask_embeds_iff (hf.comp Sum.inl_injective)]
    simp only [Signal.rename_rename, and_assoc]
    exact and_congr_right' and_comm

/-- Split off an arbitrary mask to be applied last. -/
lemma press_masks_split (M : α → Mask) (x : α → Signal R L X) (i : α) :
    (T.masks M x).press P t (BoseWeight.rename Sum.inl w) =
      ((T.masks (fun j : {j // j ≠ i} => M j) (fun j => x j)).mask (M i)
        (Signal.rename Sum.inl (x i))).press P t
        (BoseWeight.rename Sum.inl (BoseWeight.rename Sum.inl w)) := by
  classical
  let := Fintype.ofFinite α
  rw [press_masks_mask_comm _ _ ht]
  have h := T.normPress_split P ht w M x i
  rw [normPress_eq, normPress_eq, ← sub_sum,
    ← Fintype.sum_eq_add_sum_subtype_ne (fun j => (M j).dummy t) i] at h
  simpa only [EReal.sub_add_cancel] using
    congrArg (· + (↑(∑ j, (M j).dummy t) : EReal)) h

end
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Mask_Compare
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.powers_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.lin_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.lin_unit _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pricing.adjust_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Normalization and comparison for mask families

The lower mask law means that, after subtracting each dummy cost,
adding masks can only increase pressure. This gives a comparison
principle: to bound normalized pressure for a family `M` in terms of
that of `N`, it suffices to bound `M` relative to a system with `N`
already present.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

variable {R K L X α β : Type} [CommRing R] [Field K]
  [Finite L] [Finite X] [Finite α] [Finite β]
  [Mask.Law] (T : Bose R L X) (P : Pricing R K) {t : ℝ} (ht : 0 < t) (w : BoseWeight K L X)
  (M : α → Mask) (x : α → Signal R L X) (N : β → Mask) (y : β → Signal R L X)

include ht

lemma press_le_normPress : T.press P t w ≤ T.normPress P t M x w := by
  induction h : Nat.card α using Nat.strong_induction_on generalizing X α with
  | h n ih =>
    cases isEmpty_or_nonempty α with
    | inl _ => exact le_of_eq (T.normPress_empty P ht w M x).symm
    | inr hα =>
      obtain ⟨i⟩ := hα
      rw [T.normPress_split P ht w M x i, EReal.le_sub_iff_add_le (by simp) (by simp)]
      have hlt : Nat.card {j // j ≠ i} < n := by
        rw [← h]
        exact Finite.card_subtype_lt fun hi => hi rfl
      exact (Mask.Law.lower T P ht w _ _).trans (ih _ hlt _ _ _ _ rfl)

lemma normPress_add_le :
    T.normPress P t M x w + (↑(∑ᶠ j, (N j).dummy t) : EReal) ≤
      (T.masks N y).normPress P t M (fun i => Signal.rename Sum.inl (x i))
        (BoseWeight.rename Sum.inl w) := by
  rw [normPress, normPress, ← press_masks_masks_comm _ _ ht,
    sub_eq_add_neg, add_right_comm, ← sub_eq_add_neg]
  refine EReal.sub_le_sub ?_ le_rfl
  exact EReal.add_le_of_le_sub ((T.masks M x).press_le_normPress P ht _ N _)

/-- Compare two families by adding one family to a system with the other. -/
lemma normPress_compare {C : EReal}
    (h : (T.masks N y).normPress P t M (fun i => Signal.rename Sum.inl (x i))
        (BoseWeight.rename Sum.inl w) ≤
      (T.masks N y).press P t (BoseWeight.rename Sum.inl w) + C) :
    T.normPress P t M x w ≤ T.normPress P t N y w + C := by
  conv_rhs => lhs; rw [normPress]
  rw [sub_eq_add_neg, add_right_comm, ← sub_eq_add_neg,
    EReal.le_sub_iff_add_le (by simp) (by simp)]
  exact (T.normPress_add_le P ht w M x N y).trans h

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_MaskPrice_Basic
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_finite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_nonempty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instSigmaFinitePlaneRadial _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.powers_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.lin_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.lin_unit _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_toPL _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData.loweredDual_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_neg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_pair _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_smul _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_dual _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pricing.adjust_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.center_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.comap_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.comap_encode _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.comap_id _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copies_empty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copies_le_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copies_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copy_const _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copy_le_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.expand_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.has_const _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.join_const _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.join_le_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.map_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.map_id _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_finset_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.separates_map_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_layout _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_map _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_append _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_cons _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_nil _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.norm_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Real-valuedness and basic properties of mask price

Negative profile at zero ensures real-values: upper bound by the mask law
with the read from the full label at zero, lower bound general.
-/

section

open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Pricing

variable {R K L α : Type} [CommRing R] [Field K] [Finite L] [Nonempty L]

lemma maskPrice_empty [Bose.Law] [Finite α] [IsEmpty α]
    (P : Pricing R K) {t : ℝ} (ht : 0 < t) (V : View Plane L)
    (M : α → Mask) (x : α → L → R) :
    P.maskPrice t V M x = P.price.center V := by
  rw [maskPrice, Bose.normPress_empty _ _ ht, (Bose.Law.at_scale P ht).press_empty,
    EReal.toReal_coe]

variable [Mask.Law] (P : Pricing R K) {t : ℝ} (ht : 0 < t)
  (V : View Plane L) {M : α → Mask} (hM : ∀ i, (M i).profile 0 < 0) (x : α → L → R)
include ht

private lemma lower [Finite α] (M : α → Mask) (x : α → L → R) :
    ↑(P.price.center V) ≤ (Bose.empty R V).normPress P t M (fun i => Signal.C (x i)) := by
  rw [← (Bose.Law.at_scale P ht).press_empty]
  exact Bose.press_le_normPress _ _ ht _ _ _

include hM

private lemma finite_aux [Finite α] :
    ((Bose.empty R V).masks M (fun i => Signal.C (x i))).press P t
      (BoseWeight.rename Sum.inl 1) ≠ ⊤ := by
  induction h : Nat.card α using Nat.strong_induction_on generalizing α with
  | h n ih =>
    cases isEmpty_or_nonempty α with
    | inl _ =>
      rw [Bose.press_masks_empty _ _ ht, (Bose.Law.at_scale P ht).press_empty]
      simp
    | inr hα =>
      obtain ⟨i⟩ := hα
      rw [Bose.press_masks_split _ _ ht _ _ _ i, Signal.rename_C]
      apply ne_top_of_le_ne_top _ (Mask.Law.upper _ P ht _ _ (.tap (Bose.Taps.center _))
        (by simpa using hM i))
      refine EReal.add_ne_top (EReal.add_ne_top ?_ (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
      have hlt : Nat.card {j // j ≠ i} < n := by
        rw [← h]
        exact Finite.card_subtype_lt fun hi => hi rfl
      exact ih _ hlt (M := fun j : {j // j ≠ i} => M j) (fun j => hM j) (fun j => x j) rfl

lemma coe_maskPrice [Finite α] :
    (↑(P.maskPrice t V M x) : EReal) =
      (Bose.empty R V).normPress P t M (fun i => Signal.C (x i)) := by
  refine EReal.coe_toReal ?_ ((EReal.bot_lt_coe _).trans_le (lower P ht V M x)).ne'
  rw [Bose.normPress, sub_eq_add_neg]
  exact EReal.add_ne_top (finite_aux P ht V hM x) (by simp)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Pricing
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Low_Local
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.finPlaceEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_twist _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_id _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_mul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_one _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_uniformizer _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Idele.count_ideal _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_ofHom _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subgroup_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subring_fin _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Arith.fin_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.mem_overPlaces _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.Arith.overPlaces_pPlaces _root_.OAI.NumberTheory.Transcendence.Artin.mem_above
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Coefficient ring for local tag certificates

At a finite place we can construct certificates over the valuation ring in
the number field itself. (In particular we can use the same thermal fields
as in product-formula variations; no completion morphisms needed.) Package
a few corollaries of the place API in these terms.
-/

noncomputable section

open NumberField IsLocalRing WithZero

namespace OAI.NumberTheory.Transcendence.Arith.FinPlace

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K)

lemma residue_toWhole_eq_zero (x : 𝓞 K) :
    residue _ (v.toWhole x) = 0 ↔ x ∈ v.asIdeal := by
  rw [residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
  exact v.valuation_lt_one_iff_mem (K := K) x

/-- At unramified places, congruence mod the maximal ideal implies congruence mod `p`. -/
lemma resPrime_dvd_whole (he : v.e = 1) (x : v.whole) (hx : residue _ x = 0) :
    (v.resPrime.val : v.whole) ∣ x := by
  rw [residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff, ← exp_zero] at hx
  apply (Valuation.valuationSubring.integers _).dvd_of_le
  rw [map_natCast, valuation_resPrime, he, Nat.cast_one]
  change v.valuation K (x : K) ≤ _
  generalize v.valuation K (x : K) = z at hx ⊢
  by_cases hz : z = 0
  · simp [hz]
  rw [← exp_log hz, exp_lt_exp] at hx
  rw [← exp_log hz, exp_le_exp]
  omega

end OAI.NumberTheory.Transcendence.Arith.FinPlace
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Sensor_Mask
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_finite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_nonempty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instSigmaFinitePlaneRadial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_toPL _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData.loweredDual_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.share_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.share_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_neg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_pair _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_smul _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_dual _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pricing.adjust_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_append _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_cons _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_nil _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Sensor as mask -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
open OAI.NumberTheory.Transcendence.Tensor

namespace Tent

variable (t : Tent)

@[simp] lemma mask_sideProfile (y) (P : Plane) :
    t.mask.sideProfile y P = t.g (P 0) := by
  apply eq_of_forall_ge_iff
  intro
  simp [Mask.sideProfile, Option.forall, g_le, mask, Mask.sideFacet]

@[simp] lemma mask_profile (P : Plane) :
    t.mask.profile P = t.W (P 0) := by
  apply eq_of_forall_le_iff
  intro
  simp [Mask.profile, Option.forall, W, Mask.clause]

end Tent

namespace Sensors

variable {R L : Type} (S : Sensors R L)

lemma neg (i : S.I) : (S.masks i).profile 0 < 0 :=
  (S.tent i).mask_neg

end Sensors
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Sensor_Defs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sensor systems and prices

A sensor has one input and the two-clause mask of a tent over the
horizontal coordinate. Here we equip a sensor family with labels and a
price, and pass to the barred limit.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
open Filter

lemma barFilter_le : barFilter ≤ atTop := Ultrafilter.of_le _

lemma barFilter_pos : ∀ᶠ t in barFilter, 0 < t :=
  (eventually_gt_atTop 0).filter_mono barFilter_le

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_PL_Cvx
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_finite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_nonempty _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

lemma cvx_sup'_pl {s : Finset Pair} (hs : s.Nonempty) :
    (s.sup' hs Pair.pl).Cvx := ⟨_, _, rfl⟩

/-! ### Recession -/

open Filter Topology

end PL
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_PL_Match
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_finite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_nonempty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instSigmaFinitePlaneRadial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_profile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_sideProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_toPL _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData.loweredDual_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideFacet_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideFacet_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_neg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_pair _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_smul _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_dual _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pricing.adjust_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_append _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_cons _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_nil _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.norm_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Matching affine pairs

For finite sets of pairs `s` and `t`, Fourier--Motzkin elimination supplies a
finite set of matches in the convex hulls (`Pair.matching`). Any upper bound on
the matched evaluations at `X` can be realized as an upper bound for all
`p ∈ s`, `q ∈ t` on a common splitting `P + Q = X` of the momentum. We'll use it
both for exact infimal convolution and to recognize affine minorants of finite
maxima (needed to interpolate taps).
-/

section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis


namespace Pair

variable {s : Finset Pair}

/-- Any pair below an envelope is dominated by interpolation in the convex
hull (same site, possibly lower intercept). -/
lemma dominated_of_le {a : Pair} (hs : s.Nonempty) (ha : a.pl ≤ s.sup' hs Pair.pl) :
    ∃ p ∈ convexHull ℝ (s : Set Pair), p.site = a.site ∧ a.b ≤ p.b := by
  let q : Pair := ⟨a.site, -a.b⟩
  obtain ⟨u, hu, elim⟩ := matching s {q}
  -- If all matches cost at most `r` at zero, then `0 ≤ r` by elimination.
  have h (r) (hr : ∀ x ∈ u, x.1 0 + x.2.b ≤ r) : 0 ≤ r := by
    obtain ⟨P, Q, e, h⟩ := elim 0 r hr
    have he : Q = -P := by linear_combination (norm := abel) e
    subst Q
    have hp := ha P
    rw [PL.sup'_apply] at hp
    obtain ⟨p, hp', hp⟩ := (Finset.le_sup'_iff hs).mp hp
    specialize h p hp' q (Finset.mem_singleton_self _)
    have : q (-P) = -a P := by simp [q, apply_def] <;> ring
    rw [this] at h
    change a P ≤ p P at hp
    linarith only [h, hp]
  have hn : u.Nonempty := by
    by_contra hempty
    specialize h (-1) (fun _ hx => (hempty ⟨_, hx⟩).elim)
    linarith
  obtain ⟨x, hx, hmax⟩ := u.exists_max_image (fun x => x.1 0 + x.2.b) hn
  specialize h _ hmax
  obtain ⟨h₁, h₂, he⟩ := hu x hx
  have hq : x.2 = q := by simpa using h₂
  rw [hq] at h he
  exact ⟨_, h₁, he, sub_nonneg.mp (by simpa [q, sub_eq_add_neg] using h)⟩

lemma mem_of_le {A : Set Pair} (hA : Convex ℝ A)
    (down : ∀ x a b, b ≤ a → Pair.mk x a ∈ A → Pair.mk x b ∈ A)
    (hs : s.Nonempty) (h : (s : Set Pair) ⊆ A)
    {p : Pair} (hp : p.pl ≤ s.sup' hs Pair.pl) : p ∈ A := by
  obtain ⟨q, hq, e, hb⟩ := dominated_of_le hs hp
  apply down p.site q.b p.b hb
  rw [← e]
  exact convexHull_min h hA hq

lemma pl_le_iff (p q : Pair) :
    p.pl ≤ q.pl ↔ p.site = q.site ∧ p.b ≤ q.b := by
  constructor
  · intro h
    obtain ⟨r, hr, he, hb⟩ := dominated_of_le (a := p) (Finset.singleton_nonempty q) (by simpa)
    have : r = q := by simpa using hr
    subst r
    exact ⟨he.symm, hb⟩
  · rintro ⟨he, hb⟩ P
    simpa [apply_def, he]

end Pair
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Bose_TapPL
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_finite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_nonempty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instSigmaFinitePlaneRadial _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tap/read calculus

Elementary sums and powers of reads and tapped reads. In particular in
characteristic `p`, we can raise an arbitrary read to a `p`-power.
Also, closure of tapped reads under maxima and products.
-/

section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

open OAI.NumberTheory.Transcendence.Tensor

variable {R L X : Type} [CommRing R] {T : Bose R L X}
  {x y : Signal R L X} {f g : PL} {ι : Type*}

/-! ## Sums and comparisons -/

lemma Read.sup' {s : Finset ι} (hs : s.Nonempty) {f : ι → PL}
    (h : ∀ i ∈ s, T.Read x (f i)) : T.Read x (s.sup' hs f) :=
  Finset.sup'_induction hs _ (fun _ h₁ _ h₂ => h₁.sup h₂) h

lemma Read.zero (f : PL) : T.Read 0 f := by
  induction f using PL.induction with
  | pair a => exact .tap (.zero a)
  | sup _ _ h h' => exact h.sup h'
  | inf _ _ h _ => exact h.mono inf_le_left

lemma Read.add_same (hx : T.Read x f) (hy : T.Read y f) :
    T.Read (x + y) f :=
  (hx.add hy).mono (le_inf le_rfl le_rfl)

lemma Read.sum {s : Finset ι} {z : ι → Signal R L X}
    (h : ∀ i ∈ s, T.Read (z i) f) : T.Read (∑ i ∈ s, z i) f :=
  Finset.sum_induction _ (fun x => T.Read x f) (fun _ _ => Read.add_same) (.zero f) h

namespace Tapped

/-- A tapped read implies a read. -/
lemma read (hx : T.Tapped x f) : T.Read x f := by
  obtain ⟨⟨s, hs, rfl⟩, h⟩ := hx
  exact .sup' hs fun _ ha => .tap (h _ (Finset.le_sup' _ ha))

end Tapped

/-! ## Powers -/

/-! ## Maxima and products of tapped reads -/

lemma Taps.tapped {a : Pair} (hx : T.Taps x a) : T.Tapped x a.pl := by
  refine ⟨a.cvx, fun b hb => ?_⟩
  obtain ⟨e, h⟩ := (b.pl_le_iff a).mp hb
  change T.Taps x ⟨b.site, b.b⟩
  rw [e]
  exact hx.lower h

/-- A finite set of taps gives all taps under the corresponding profile.
Uses the downward convex hull characterization. -/
lemma tapped_sup'_pl {s : Finset Pair} (hs : s.Nonempty) (h : ∀ a ∈ s, T.Taps x a) :
    T.Tapped x (s.sup' hs Pair.pl) :=
  ⟨PL.cvx_sup'_pl hs, fun _ ha =>
    Pair.mem_of_le (A := {a | T.Taps x a})
      (fun _ ha _ hb _ _ => Taps.convex ha hb)
      (fun _ _ _ hab ha => Taps.lower ha hab) hs (fun {_} => h _) ha⟩

lemma Tapped.sup (hf : T.Tapped x f) (hg : T.Tapped x g) :
    T.Tapped x (f ⊔ g) := by
  classical
  obtain ⟨s, hs, rfl⟩ := hf.1
  obtain ⟨u, hu, rfl⟩ := hg.1
  rw [← Finset.sup'_union hs hu]
  refine tapped_sup'_pl _ fun a ha => ?_
  rcases Finset.mem_union.mp ha with ha | ha
  · exact hf.2 a (Finset.le_sup' _ ha)
  · exact hg.2 a (Finset.le_sup' _ ha)

lemma Tapped.finSup [Finite ι] [Nonempty ι] {f : ι → PL}
    (h : ∀ i, T.Tapped x (f i)) : T.Tapped x (finSup f) :=
  finSup_induction (fun _ _ => Tapped.sup) h

lemma Read.finSup [Finite ι] [Nonempty ι] {f : ι → PL}
    (h : ∀ i, T.Read x (f i)) : T.Read x (finSup f) :=
  finSup_induction (fun _ _ => Read.sup) h

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Mask_Read
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reading from applied masks

For each clause we can read its share at the corresponding profile,
indeed by taps because the clause is convex. Thus we can read
the input signal at the whole mask profile.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable {R L X : Type} [CommRing R]

namespace Mask.Applied

variable {M : Mask} {T : Bose R L X} {j : M.Y → X} {z : Signal R L X}
  (h : M.Applied T j z)

include h

lemma tappedShare (c : Option M.Y) :
    T.Tapped (M.share j z c) (M.clause c) := by
  cases c with
  | none => exact Bose.Tapped.finSup fun i => (h.head i).tapped
  | some y => exact Bose.Tapped.finSup fun i => (h.sideFacet y i).tapped

lemma read : T.Read z M.profile := by
  rw [← M.sum_share j z]
  exact .sum fun c _ => (h.tappedShare c).read.mono (finInf_le M.clause c)

end Mask.Applied

namespace Bose

variable {α : Type} [Finite α] (T : Bose R L X)

lemma read_mask (M : Mask) (z : Signal R L X) :
    (T.mask M z).Read (Signal.rename Sum.inl z) M.profile :=
  (T.applied_mask M z).read

end Bose
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_MaskPrice_Read
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instSigmaFinitePlaneRadial _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading genuine signals from a family of masks -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View

open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {R L α : Type} [CommRing R] [Finite α]
variable (V : View Plane L) (M : α → Mask) (x : α → L → R)

lemma applied_maskBose (i : α) :
    (M i).Applied (V.maskBose M x) (fun y => Sum.inr ⟨i, y⟩) (Signal.C (x i)) := by
  simpa only [Signal.rename_C] using
    (Bose.empty R V).applied_masks M (fun j => Signal.C (x j)) i

lemma read_maskBose (i : α) :
    (V.maskBose M x).Read (Signal.C (x i)) (M i).profile :=
  (V.applied_maskBose M x i).read

end OAI.NumberTheory.ExtendedRiemannHypothesis.View
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Sensor_Read
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instSigmaFinitePlaneRadial _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The read of a sensor -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensors

open OAI.NumberTheory.Transcendence.Tensor (Plane)

lemma Has.read {R L : Type} [CommRing R]
    {S : Sensors R L} {z : L → R} {t : Tent}
    (V : View Plane L) (h : S.Has z t) :
    (S.bose V).Read (Signal.C z) t.mask.profile := by
  obtain ⟨i, rfl, rfl⟩ := h
  exact V.read_maskBose S.masks S.z i

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensors
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Measure_Hyperbolic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
## Scalar calculations for Bose density
-/

noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure

open Real Filter Set
open scoped Topology

variable {t x : ℝ}

/-- Hyperbolic Lazarević inequality in the form needed for the sharp bound. -/
private theorem mul_cosh_le (hx : 0 ≤ x) : x ^ 3 * cosh x ≤ sinh x ^ 3 := by
  let r (x : ℝ) := cosh x ^ (1 / 3 : ℝ)
  have rc (x) : r x ^ 3 = cosh x := by
    unfold r
    rw [← rpow_mul_natCast (cosh_pos x).le]; norm_num
  have rp (x) : 0 < r x := rpow_pos_of_pos (cosh_pos x) _
  have rd (x) : HasDerivAt r (sinh x * (1 / 3) * (r x / cosh x)) x := by
    convert! (hasDerivAt_cosh x).rpow_const (p := 1 / 3) (.inl (cosh_pos x).ne') using 1
    all_goals try with_reducible_and_instances rfl
    rw [rpow_sub_one (cosh_pos x).ne']
  have d (x) : HasDerivAt (fun x => sinh x / r x - x)
      ((r x ^ 2 - 1) ^ 2 * (2 * r x ^ 2 + 1) / (3 * cosh x * r x)) x := by
    convert! ((hasDerivAt_sinh x).div (rd x) (rp x).ne').sub (hasDerivAt_id' x) using 1
    all_goals try with_reducible_and_instances rfl
    rw [← rc]
    have := rp x
    field_simp
    have h := cosh_sq_sub_sinh_sq x
    rw [← rc] at h
    linear_combination -h
  have h := monotone_of_hasDerivAt_nonneg d (fun x => by have := rp x; dsimp <;> positivity) hx
  simp only [sinh_zero, zero_div, sub_zero, sub_nonneg] at h
  rw [← rc, ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg hx (rp x).le) ((le_div_iff₀ (rp x)).mp h) _

theorem kernel_le (ht : 0 < t) (hx : 0 < x) :
    kernel t x ≤ 1 / (π * x ^ 4) := by
  have hy : 0 < x / (2 * t) := by positivity
  have : 0 < sinh (x / (2 * t)) := sinh_pos_iff.mpr hy
  have h := mul_cosh_le hy.le
  unfold kernel
  field_simp at h ⊢
  linear_combination h

end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Measure_Hinge
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_finite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_nonempty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instSigmaFinitePlaneRadial _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_profile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_sideProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_toPL _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData.loweredDual_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideFacet_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideFacet_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_neg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_pair _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_smul _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_dual _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pricing.adjust_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.norm_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Hinge sums and Bose integrability

For a hinge `P ↦ (p P)⁺` vanishing near zero (`p.b < 0`),
`integral_pair_bose` gives the explicit Bose integral (hinge formula).
Finite sums of such hinges are likewise integrable, and can serve as
majorants for other functions of linear growth vanishing near zero.
-/

noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open Real Filter MeasureTheory
open scoped Topology RealInnerProductSpace
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open BoseMeasure

section

variable {p : Pair} {t : ℝ}

namespace BoseMeasure

namespace IsSum

variable {f : PL}

theorem nonneg (hf : IsSum f) : 0 ≤ f := by
  induction hf with
  | zero => exact le_rfl
  | hinge _ => exact posPart_nonneg _
  | add _ _ ih jh => exact add_nonneg ih jh

end IsSum

/-! ### Four-hinge buffer -/

local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

private theorem buffer_apply (a : ℝ) (P : Plane) :
    buffer a P = ∑ i, ((⟪e i, P⟫ - a)⁺ + (⟪-e i, P⟫ - a)⁺) := by
  rw [buffer, PL.sum_apply]
  simp [posPart_def, sub_eq_add_neg]

variable {a : ℝ} {P : Plane}

theorem buffer_sum (ha : 0 < a) : IsSum (buffer a) := by
  rw [buffer, Fin.sum_univ_two]
  exact .add (.add (.hinge (neg_neg_of_pos ha)) (.hinge (neg_neg_of_pos ha)))
    (.add (.hinge (neg_neg_of_pos ha)) (.hinge (neg_neg_of_pos ha)))

/-- Buffer pays at least half the norm past radius `4*a`. -/
theorem buffer_bound (h : 4 * a ≤ ‖P‖) : ‖P‖ ≤ 2 * buffer a P := by
  have : ‖P‖ ≤ buffer a P + 2 * a := by
    nth_rw 1 [← (e).sum_repr' P]
    refine (norm_sum_le ..).trans ?_
    rw [buffer_apply, show 2*a = ∑ _i : Fin 2, a by simp, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_smul, (e).norm_eq_one, mul_one, Real.norm_eq_abs, inner_neg_left]
    generalize ⟪e i, P⟫ = x
    exact abs_le'.mpr ⟨by linarith [le_posPart (x-a), posPart_nonneg (-x-a)],
      by linarith [le_posPart (-x-a), posPart_nonneg (x-a)]⟩
  linarith

/-- Any function vanishing near the origin, of at most linear growth, can be
majorized by a scaled four-hinge buffer. -/
theorem exists_buffer {f : Plane → ℝ}
    (hz : ∀ᶠ P in 𝓝 0, f P = 0) (hg : ∃ C, ∀ P, f P ≤ C * (1 + ‖P‖)) :
    ∃ a > 0, ∃ c ≥ 0, ∀ P, f P ≤ c * buffer a P := by
  obtain ⟨C, hC⟩ := hg
  have hC0 : 0 ≤ C := by simpa [hz.self_of_nhds] using hC 0
  obtain ⟨r, hr, hz⟩ := Metric.eventually_nhds_iff.mp hz
  have ha : 0 < r/4 := by positivity
  refine ⟨r/4, ha, C * (1/r + 1) * 2, by positivity, fun P => ?_⟩
  rcases lt_or_ge ‖P‖ r with h | h
  · rw [hz (by simpa using h)]
    exact mul_nonneg (by positivity) ((buffer_sum ha).nonneg P)
  calc
    f P ≤ C * (1 + ‖P‖) := hC _
    _ ≤ C * ((1/r + 1) * ‖P‖) := by
      apply mul_le_mul_of_nonneg_left _ hC0
      field_simp
      linarith
    _ ≤ C * ((1/r + 1) * (2 * buffer (r/4) P)) := by
      gcongr
      exact buffer_bound (by linarith)
    _ = _ := by ring

theorem exists_sum {f : Plane → ℝ}
    (hz : ∀ᶠ P in 𝓝 0, f P = 0) (hg : ∃ C, ∀ P, f P ≤ C * (1 + ‖P‖)) :
    ∃ s, IsSum s ∧ f ≤ s := by
  obtain ⟨_, ha, _, hc, h⟩ := exists_buffer hz hg
  exact ⟨_, (buffer_sum ha).smul hc, h⟩

theorem norm_le (f : PL) (hz : f 0 = 0) :
    ∃ C ≥ 0, ∀ P, ‖f P‖ ≤ C * ‖P‖ := by
  obtain ⟨C, h⟩ := f.exists_lipschitz
  exact ⟨C, C.coe_nonneg, fun P => by simpa [hz] using h.dist_le_mul P 0⟩

theorem linear_growth (f : PL) (hz : f 0 = 0) :
    ∃ C, ∀ P, ‖f P‖ ≤ C * (1 + ‖P‖) := by
  obtain ⟨C, hc, h⟩ := norm_le f hz
  exact ⟨C, fun P => (h P).trans (by gcongr; linarith)⟩

end BoseMeasure

/-- Bose integrability from vanishing near zero and at-most-linear growth. -/
theorem integrable_bose_of_le {f : Plane → ℝ} (hm : Measurable f)
    (hz : ∀ᶠ P in 𝓝 0, f P = 0) (hg : ∃ C, ∀ P, ‖f P‖ ≤ C * (1 + ‖P‖)) (t : ℝ) :
    Integrable f (bose t) := by
  obtain ⟨_, hs, h⟩ := exists_sum (f := fun P => ‖f P‖)
    (hz.mono fun _ h => norm_eq_zero.mpr h) hg
  exact (hs.integrable t).mono' hm.aestronglyMeasurable (Eventually.of_forall h)

/-- A PL function vanishing near zero is Bose integrable. -/
theorem PL.integrable_bose (h : PL) (h0 : ∀ᶠ P in 𝓝 0, h P = 0) (t : ℝ) :
    Integrable h (bose t) :=
  integrable_bose_of_le h.continuous.measurable h0 (linear_growth h h0.self_of_nhds) t

end

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Mask_Integrable
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instSigmaFinitePlaneRadial _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Integrability for masks

The strict conditions at the origin ensure that the pressure
increments estimated by profiles have integrable Bose kernels,
despite the singularity of the measure.
-/

section

open Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

lemma PL.eventually_lt {f g : PL} {x : OAI.NumberTheory.Transcendence.Tensor.Plane} (h : f x < g x) :
    ∀ᶠ p in 𝓝 x, f p < g p :=
  f.continuous.continuousAt.eventually_lt g.continuous.continuousAt h

lemma PL.integrable_excess {f g : PL} (h : f 0 < g 0) (t : ℝ) :
    Integrable (fun p => (f p - g p)⁺) (bose t) := by
  apply ((f - g) ⊔ 0).integrable_bose _ t
  filter_upwards [eventually_lt h] with p hp
  exact posPart_eq_zero.mpr (sub_nonpos.mpr hp.le)

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Mask_Envelope
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instSigmaFinitePlaneRadial _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_profile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_sideProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.norm_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Upper envelopes for mask families

A single nonnegative function (budget) can cover several masks
on the same signal: charge at most the integral of the budget,
not the sum of separate bounds. More generally we allow an arbitrary
finite collection of budgets each earmarked for a particular signal.
Each mask is either covered by an existing read, or by such a read
together with one budget for the signal.

We also give simpler formulations with an individual upper bound
for each mask, or when every mask is already covered by the existing
reads. In each case we can use as reference system either the base
system or the one after applying another family.
-/

open OAI.NumberTheory.Transcendence.Tensor MeasureTheory

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

variable {R K L X α β γ : Type} [CommRing R] [Field K] [Fintype γ]

-- Charge an expense to a budget. `can j` indicates budgets
-- earmarked for this signal. If no charge needed, no update.
private lemma charge {μ : Measure Plane} {b : γ → Plane → ℝ} {d : Plane → ℝ}
    (can : γ → Prop) (hb : ∀ j, Integrable (b j) μ) (hpos : ∀ j p, 0 ≤ b j p)
    (hd : Integrable d μ) (h : d = 0 ∨ ∃ j, can j ∧ d ≤ b j) :
    ∃ b' : γ → Plane → ℝ, (∀ j, Integrable (b' j) μ) ∧ (∀ j p, 0 ≤ b' j p) ∧
      (∀ j, b' j = b j ∨ can j ∧ b' j = b j - d) ∧
      (∫ p, d p ∂μ) + ∑ j, ∫ p, b' j p ∂μ = ∑ j, ∫ p, b j p ∂μ := by
  classical
  rcases h with rfl | ⟨j, hj, hj'⟩
  · exact ⟨b, hb, hpos, fun _ => .inl rfl, by simp⟩
  refine ⟨fun k => if k = j then b k - d else b k, ?_, ?_, ?_, ?_⟩ <;> beta_reduce
  · intro k
    split
    · exact (hb k).sub hd
    · exact hb k
  · intro k
    split
    · subst k
      exact fun p => sub_nonneg.mpr (hj' p)
    · exact hpos k
  · intro k
    split
    · subst k
      exact .inr ⟨hj, rfl⟩
    · exact .inl rfl
  · conv_lhs => rhs; rw [Fintype.sum_eq_add_sum_subtype_ne _ j]
    conv_rhs => rw [Fintype.sum_eq_add_sum_subtype_ne _ j]
    rw [ite_eq_left rfl, integral_sub' (hb j) hd, ← add_assoc, add_sub_cancel]
    exact congrArg _ (Finset.sum_congr rfl fun k _ => by rw [ite_eq_right k.prop])

private lemma peel [Finite α] {t : ℝ} {b : γ → Plane → ℝ} {z : γ → Signal R L X}
    {T : Bose R L X} {M : α → Mask} {x : α → Signal R L X}
    (hb : ∀ j, Integrable (b j) (bose t)) (hpos : ∀ j p, 0 ≤ b j p)
    (hr : ∀ k, T.Covered (M k) (x k) b z) (i : α) :
    ∃ (G : PL) (b' : γ → Plane → ℝ), T.Read (x i) G ∧ (M i).profile 0 < G 0 ∧
      ((∫ p, ((M i).profile p - G p)⁺ ∂bose t) + ∑ j, ∫ p, b' j p ∂bose t =
        ∑ j, ∫ p, b j p ∂bose t) ∧
      (∀ j, Integrable (b' j) (bose t)) ∧ (∀ j p, 0 ≤ b' j p) ∧
      ∀ k, (T.mask (M i) (x i)).Covered (M k) (Signal.rename Sum.inl (x k)) b'
        (fun j => Signal.rename Sum.inl (z j)) := by
  unfold Covered at *
  choose g hg hlt hcover using hr
  -- Combine the reads of this signal.
  have : Nonempty {k // x k = x i} := ⟨⟨i, rfl⟩⟩
  let G := finSup (fun k : {k // x k = x i} => g k)
  have hG : T.Read (x i) G := .finSup fun k => by
    have hh := hg k
    rw [k.prop] at hh
    exact hh
  have hle (k) (hk : x k = x i) : g k ≤ G :=
    le_finSup (fun k : {k // x k = x i} => g k) ⟨k, hk⟩
  have hzero := (hlt i).trans_le (hle i rfl 0)
  -- Pay only the excess over G.
  let d := fun p => ((M i).profile p - G p)⁺
  have hc : d = 0 ∨ ∃ j, x i = z j ∧ d ≤ b j := by
    rcases hcover i with h | ⟨j, hx, h⟩
    · left
      exact funext fun p => posPart_eq_zero.mpr (sub_nonpos.mpr ((h p).trans (hle i rfl p)))
    · right
      refine ⟨j, hx, fun p => max_le (sub_le_iff_le_add'.mpr ?_) (hpos j p)⟩
      exact (h p).trans (add_le_add_left (hle i rfl p) _)
  obtain ⟨b', hb', hpos', hupd, hsum⟩ := charge (fun j => x i = z j) hb hpos
    (PL.integrable_excess hzero t) hc
  refine ⟨G, b', hG, hzero, hsum, hb', hpos', fun k => ?_⟩
  have e := T.embeds_mask (M i) (x i)
  rcases hcover k with h | ⟨j, hx, h⟩
  · exact ⟨g k, e.read (hg k), hlt k, .inl h⟩
  rcases hupd j with hb | ⟨hj, hb⟩
  · exact ⟨g k, e.read (hg k), hlt k, .inr ⟨j, congrArg _ hx, hb.symm ▸ h⟩⟩
  -- Strengthened read covers the mask with the reduced budget.
  have hk : x k = x i := hx.trans hj.symm
  refine ⟨G ⊔ (M i).profile, ?_, ?_, .inr ⟨j, congrArg _ hx, ?_⟩⟩
  · rw [hk]
    exact .sup (e.read hG) (T.read_mask _ _)
  · exact (hlt k).trans_le ((hle k hk 0).trans (le_max_left _ _))
  · intro p
    have hd : G p + d p = max (G p) ((M i).profile p) := by
      change _ + max _ 0 = _
      rw [add_max, add_zero, add_sub_cancel, max_comm]
    rw [PL.sup_apply, hb, Pi.sub_apply, ← hd, add_assoc, add_sub_cancel]
    exact (h p).trans (add_le_add_left (hle k hk p) _)

section

variable [Finite L] [Finite X] [Finite β] [Mask.Law]
  (T : Bose R L X) (P : Pricing R K) {t : ℝ} (ht : 0 < t) (w : BoseWeight K L X)
  (M : α → Mask) (x : α → Signal R L X) (N : β → Mask) (y : β → Signal R L X)

include ht

/-- Budget upper bound relative to the base system. -/
lemma normPress_le_base_budget [Finite α] {b : γ → Plane → ℝ} (z : γ → Signal R L X)
    (hb : ∀ j, Integrable (b j) (bose t)) (hpos : ∀ j p, 0 ≤ b j p)
    (hr : ∀ i, ∃ g, T.Read (x i) g ∧ (M i).profile 0 < g 0 ∧
      ((M i).profile ≤ g ∨ ∃ j, x i = z j ∧ ∀ p, (M i).profile p ≤ g p + b j p)) :
    T.normPress P t M x w ≤ T.press P t w + (↑(∑ j, ∫ p, b j p ∂bose t) : EReal) := by
  induction h : Nat.card α using Nat.strong_induction_on generalizing X α b with
  | h n ih =>
    cases isEmpty_or_nonempty α with
    | inl _ =>
      rw [normPress_empty _ _ ht]
      exact le_add_of_nonneg_right (EReal.coe_nonneg.mpr (Finset.sum_nonneg
        fun j _ => integral_nonneg (hpos j)))
    | inr hα =>
      obtain ⟨i⟩ := hα
      have hlt : Nat.card {j // j ≠ i} < n := by
        rw [← h]
        exact Finite.card_subtype_lt fun hi => hi rfl
      obtain ⟨G, b', hG, hzero, hsum, hb', hpos', hcov⟩ :=
        peel (T := T) (M := M) (x := x) (z := z) hb hpos hr i
      rw [T.normPress_split P ht w M x i]
      apply EReal.sub_le_of_le_add
      refine (ih _ hlt (T.mask (M i) (x i)) (BoseWeight.rename Sum.inl w)
        (fun j : {j // j ≠ i} => M j) (fun j => Signal.rename Sum.inl (x j))
        (fun j => Signal.rename Sum.inl (z j)) hb' hpos' (fun j => hcov j) rfl).trans ?_
      rw [← hsum, EReal.coe_add, add_right_comm _ (_ + _), ← add_assoc]
      exact add_le_add_left (Mask.Law.upper T P ht w _ hG hzero) _

/-- Budget upper bound relative to another mask family. -/
lemma normPress_le_budget [Finite α] {b : γ → Plane → ℝ} (z : γ → Signal R L X)
    (hb : ∀ j, Integrable (b j) (bose t)) (hpos : ∀ j p, 0 ≤ b j p)
    (hr : ∀ i, ∃ g, (T.masks N y).Read (Signal.rename Sum.inl (x i)) g ∧
      (M i).profile 0 < g 0 ∧
      ((M i).profile ≤ g ∨ ∃ j, x i = z j ∧ ∀ p, (M i).profile p ≤ g p + b j p)) :
    T.normPress P t M x w ≤
      T.normPress P t N y w + (↑(∑ j, ∫ p, b j p ∂bose t) : EReal) := by
  apply T.normPress_compare P ht
  apply normPress_le_base_budget _ _ ht _ _ _ (fun j => Signal.rename Sum.inl (z j)) hb hpos
  intro i
  obtain ⟨g, hg, h0, h⟩ := hr i
  refine ⟨g, hg, h0, h.imp_right ?_⟩
  rintro ⟨j, hj, hj'⟩
  exact ⟨j, congrArg _ hj, hj'⟩

end
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Measure_Radial
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.instContinuousMapClassPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_profile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_sideProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.norm_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sharp radial majorant

The inequality `ν_t ≤ Λ` from the manuscript's lemma `r:rescale`.
-/

noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open Real Set Filter MeasureTheory
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open BoseMeasure

private theorem vertical {r : ℝ} (hr : 0 < r) :
    ∫⁻ x : ℝ, ENNReal.ofReal (1 / (π * (r ^ 2 + x ^ 2) ^ 2)) =
      ENNReal.ofReal (1 / (2 * r ^ 3)) := by
  have hd x := ((hasDerivAt_id' x).div_const r).arctan
  have hm := monotone_of_hasDerivAt_nonneg hd (fun x => by dsimp <;> positivity)
  have hs : Function.Surjective (fun x => x/r) := fun y => ⟨y*r, mul_div_cancel_right₀ _ hr.ne'⟩
  calc
    _ = ∫⁻ θ in (fun x => arctan (x/r)) '' univ, ENNReal.ofReal (cos θ ^ 2 / (π * r ^ 3)) := by
      rw [lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn MeasurableSet.univ
        (fun x _ => (hd x).hasDerivWithinAt) (hm.monotoneOn _), Measure.restrict_univ]
      refine lintegral_congr (fun x => ?_)
      rw [cos_sq_arctan, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
    _ = _ := by
      rw [image_univ, show range (fun x => arctan (x/r)) = _ from hs.range_comp arctan, range_arctan,
        restrict_Ioo_eq_restrict_Ioc,
        ← ofReal_integral_eq_lintegral_ofReal ((show Continuous _ from ?_).integrableOn_Ioc)
          (Eventually.of_forall fun _ => by dsimp <;> positivity), integral_div,
        ← intervalIntegral.integral_of_le (by linarith [pi_pos]), integral_cos_sq]
      · congr 1
        rw [cos_neg, cos_pi_div_two]
        field_simp
        ring
      · fun_prop

/-- The Bose measure at each scale is dominated by the sharp radial majorant. -/
theorem bose_le_radial (t : ℝ) : bose t ≤ radial := by
  rcases le_or_gt t 0 with ht | ht
  · rw [bose_of_nonpos ht]
    exact bot_le
  rw [bose_def ht, radial_eq_density]
  apply withDensity_mono
  have : ∀ᵐ p : Plane ∂volume, p ≠ 0 := by simp [ae_iff]
  filter_upwards [this] with p hp
  rw [← one_div, ← vertical (norm_pos_iff.mpr hp)]
  refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ((kernel_le ht (by positivity)).trans ?_)
  rw [show 4 = 2*2 from rfl, pow_mul, sq_sqrt (by positivity)]

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Low_Expense
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_finite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_nonempty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Low sensor expenses

Apply the accounts via the grouped envelope bound, with one group per low
signal. We get:

* the excess normalized pressure after installing the sensors, at most the
  total charge plus n;
* the archimedean estimate r:lowarch, here in terms of the pressure drop
  possible when lowering intercepts, in the presence of arbitrary additional
  sensors.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation

open MeasureTheory Real NumberField
open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace Sensors

open Filter
variable [Mask.Law] [Sensors.Law]
variable {R L A : Type} [CommRing R] [Field A] [Finite L] [Nonempty L]

private lemma bar_empty (V : View Plane L) (P : Pricing R A) :
    empty.bar V P = P.price.center V := by
  have : IsEmpty (empty (R := R) (L := L)).I := inferInstanceAs (IsEmpty Empty)
  refine tendsto_nhds_unique (Law.tendsto _ _ _) (tendsto_const_nhds.congr' ?_)
  filter_upwards [barFilter_pos] with t ht
  exact (P.maskPrice_empty ht V _ _).symm

/-- Grouped allowance for comparing sensor costs: in passing from
reference T to S, profiles in S are paid to the extent that they
exceed existing reads in T. One allowance per group (sensors on
a common signal) suffices, by the envelope principle. -/
private lemma grouped
    (S T : Sensors R L) (V : View Plane L) (P : Pricing R A)
    {ι : Type} [Fintype ι] (x : ι → L → R) (g : ι → Plane → ℝ)
    (hn : ∀ i X, 0 ≤ g i X) (hi : ∀ i, Integrable (g i) radial)
    (h : ∀ j, ∃ f, (T.bose V).Read (Signal.C (S.z j)) f ∧
      ((∀ X : Plane, (S.tent j).W (X 0) ≤ f X) ∨
        ∃ i, S.z j = x i ∧ ∀ X : Plane, (S.tent j).W (X 0) ≤ f X + g i X)) :
    S.bar V P ≤ T.bar V P + ∑ i, ∫ X, g i X ∂radial := by
  refine le_of_tendsto_of_tendsto (Law.tendsto _ _ _) ((Law.tendsto _ _ _).add_const _) ?_
  filter_upwards [barFilter_pos] with t ht
  suffices S.price V P t ≤ T.price V P t + ∑ i, ∫ X, g i X ∂OAI.NumberTheory.ExtendedRiemannHypothesis.bose t from
    this.trans (add_le_add_right (Finset.sum_le_sum fun i _ =>
      integral_mono_measure (bose_le_radial t) (.of_forall (hn i)) (hi i)) _)
  rw [← EReal.coe_le_coe_iff, EReal.coe_add, price, price, P.coe_maskPrice ht _ S.neg,
    P.coe_maskPrice ht _ T.neg]
  refine Bose.normPress_le_budget _ _ ht _ _ _ _ _ (fun i => Signal.C (x i))
    (fun i => (hi i).mono_measure (bose_le_radial t)) hn ?_
  intro j
  rw [Signal.rename_C]
  obtain ⟨f, hf, h⟩ := h j
  have h₀ : (T.bose V).Read (Signal.C (S.z j)) 0 := by
    rw [← Pair.pl_zero]
    exact .tap (.center _)
  refine ⟨_, hf.sup h₀, (S.neg j).trans_le (le_max_right _ _), ?_⟩
  rcases h with h | ⟨i, he, h⟩
  · exact .inl fun X =>
      ((S.tent j).mask_profile X).le.trans ((h X).trans (le_max_left _ _))
  · exact .inr ⟨i, congrArg _ he, fun X => ((S.tent j).mask_profile X).le.trans
      ((h X).trans (add_le_add_left (le_max_left _ _) _))⟩

end Sensors

namespace LowSensors.Resolution

variable {K : Type} [Field K] [NumberField K]
variable {Q : DigitPrime K} {E ι : Type} [Fintype ι]
variable {r : Resolution} {b B M : ℝ} {n : ℕ}
variable {V : View Plane E} {lows : ι → Low Q E}
variable (ht : r.Tuned (log Q.q) B b) (hok : LowOK V n lows M B)

include hok

/-- Read common to all comparison systems, on a given low signal. -/
private lemma read_support [Finite E] (S : Sensors (𝓞 K) E) (i : ι) :
    (S.bose V).Read (Signal.C (lows i).x) (lows i).cell.support :=
  Bose.Read.sup' _ (fun _ hx => .tap (.holds
    (hok.holds i _ ((lows i).cell.vertices_subset hx))))

include ht

private lemma error : ∑ _ : ι, (1 / B) ≤ n := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div]
  exact (div_le_iff₀ ht.bound_pos).mpr hok.card

private lemma entropy_sum :
    4 * ∑ ij : (r.sensors lows).I, exp (-(3 * b)) / ((lows ij.1).s / 2) ≤ n := by
  change 4 * (∑ ij : Σ i, r.Index (lows i).S, _) ≤ _
  rw [Fintype.sum_sigma, Finset.mul_sum]
  exact (Finset.sum_le_sum fun i _ =>
    r.entropy _ ht (hok.card_S_le i) (hok.inv_s_le i)).trans (error ht hok)

variable [Mask.Law] [Sensors.Law] [Finite E] [Nonempty E] {A : Type} [Field A]
variable (P : Pricing (𝓞 K) A)

/-- Installation cost of low sensors. -/
lemma cost :
    (r.sensors lows).bar V P ≤ P.price.center V + charge lows + n := by
  choose g hn hi hc hg using fun i =>
    r.install _ ht (hok.card_S_le i) (hok.v_le i)
  refine (Sensors.grouped _ .empty _ _ (fun i => (lows i).x) g hn hi ?_).trans ?_
  · intro j
    exact ⟨_, read_support hok _ j.1, Or.inr ⟨j.1, rfl, hg _ j.2⟩⟩
  · rw [Sensors.bar_empty, add_assoc]
    refine add_le_add_right ((Finset.sum_le_sum fun i _ => hc i).trans ?_) _
    rw [Finset.sum_add_distrib]
    exact add_le_add_right (error ht hok) _

/-- The low sensors are charged for archimedean expenses with any allowance
at least n times (b² times the budget + 1). -/
lemma charged {U : ℝ} (hU : b ^ 2 * (n * M) + n ≤ U) :
    (r.sensors lows).Charged V P U := by
  have hb : 0 ≤ b := by linarith only [ht.large]
  refine ⟨fun j => (lows j.1).h, fun _ => 3 * b, fun j => (lows j.1).s / 2,
    fun j => (lows j.1).h_nonneg, fun _ => by positivity, fun j => (lows j.1).width,
    fun j => r.low_validCut (lows j.1) j.2, ?_⟩
  intro T α hα
  choose g hn hi hc hg using fun i => r.lower _ ht (hok.card_S_le i) hα
  let S := (r.sensors lows).lower (fun j => α * ((lows j.1).h + 3 * b))
  rw [sub_le_iff_le_add']
  refine (Sensors.grouped _ (S ++ T) _ _ (fun i => (lows i).x) g hn hi ?_).trans ?_
  · rintro (j | j)
    · refine ⟨_, (read_support hok _ j.1).sup
        (Sensors.Has.read V ((S.has j).inl T)), Or.inr ⟨j.1, rfl, fun X => ?_⟩⟩
      rw [PL.sup_apply, Tent.mask_profile]
      exact hg _ j.2 X
    · exact ⟨_, Sensors.Has.read V ((T.has j).inr S),
        Or.inl fun X => ((T.tent j).mask_profile X).ge⟩
  · refine add_le_add_right ((Finset.sum_le_sum fun i _ => hc i).trans ?_) _
    rw [← Finset.mul_sum, mul_assoc]
    refine mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr ?_) hα
    exact (add_le_add (mul_le_mul_of_nonneg_left hok.budget (sq_nonneg b))
      (entropy_sum ht hok)).trans hU

end LowSensors.Resolution

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Primes_Scale
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Digit.instDecidableLow _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Digit.instFinite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Digit.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.TagTest.project_l _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.TagTest.project_toCoreTest
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Regular scales

Data and asymptotic parameter in the finite comparison, following Definition a:regular
with some harmless adjustments:

* Use integer powers rather than repeatedly handling floors and real powers. Our `J`
  is large (`≥100000`), fixed. `b` is the *integer* quantity corresponding to `m^ξ` (not
  the variable for log-period in Theorem a:oneinterval). We take `m=b^J`, `X=m^2 b^100`.
  Thus we are tuning the exponents to `δ=25/(J+50)` and `ξ=1/J` rather than `ξ=δ/1000`.
  There is still plenty of slack: e.g. `m^(2+60ξ) / X = b^(-40)`.
* Drop some unused regularity conditions on the bands (such as lower bounds on lengths
  of gaps). Allow the intervals making up bands to touch. Fix the buffer and interval
  count exponents to 100.
* Use a filter for the asymptotics rather than passing everywhere to sequences.

This file also defines `BandExcess` for arbitrary prime weights; for the weights from
an inverse Frobenius, see `Scale.Excess`.
-/

section
noncomputable section

open Filter Real Set

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

namespace Scale

variable {q : ℕ} {P : ScaleParams} (s : Scale q P)

lemma m_ge : 2 ≤ s.m := s.b_ge.trans s.b_le_m

lemma m_pos : 0 < s.m := s.b_pos.trans_le s.b_le_m

lemma u_pos : 0 < s.u := by
  by_contra! h
  exact absurd s.m_ge (by rw [s.m_pow, Nat.eq_zero_of_le_zero h]; simp)

lemma tendsto_b : Tendsto b (large q P) atTop := tendsto_comap

lemma tendsto_b_real : Tendsto (fun s ↦ (s.b : ℝ)) (large q P) atTop :=
  tendsto_natCast_atTop_atTop.comp tendsto_b

end Scale

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Low_Frob
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instSigmaFinitePlaneRadial _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.powers_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.lin_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.lin_unit _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_toPL _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_neg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_smul _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.finPlaceEquiv_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_append _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_cons _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_nil _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_twist _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_id _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_mul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_one _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_uniformizer _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Idele.count_ideal _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subgroup_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subring_fin _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Arith.fin_mem_places _root_.OAI.NumberTheory.Transcendence.Artin.mem_above _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Frobenius tag certificate of a sensor

A sensor on a Frobenius translate of a signal supplies a tag-one
certificate for the signal, with profile given by the same tent
rescaled by the prime.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open NumberField Primes
open OAI.NumberTheory.Transcendence.Arith (FinPlace)

variable {K : Type} [Field K] [NumberField K]
variable {L X : Type} {v : FinPlace K} {g : Gal(K/ℚ)}

/-- Convert a read of a Frobenius translate to a tag-one certificate. -/
private lemma frobTag_aux {T : Bose v.whole L X} {x : L → 𝓞 K} {f : PL}
    (hf : IsFrob v g) (hr : T.Read (Signal.C (v.toWhole ∘ (g • x))) f) :
    T.Tag v.resPrime.val 1 (Signal.C (v.toWhole ∘ x)) (f.rescale v.resPrime.val) := by
  apply Bose.Tag.frob hr
  · have h : (v.resPrime.val : L → v.whole) ∣
        (v.toWhole ∘ x) ^ v.resPrime.val - v.toWhole ∘ (g • x) := by
      have each (l : L) : (v.resPrime.val : v.whole) ∣
          v.toWhole (x l) ^ v.resPrime.val - v.toWhole (g • x l) := by
        rw [← map_pow, ← map_sub]
        apply v.resPrime_dvd_whole hf.1
        rw [v.residue_toWhole_eq_zero]
        simpa using neg_mem (hf.2 (x l))
      choose y hy using each
      exact ⟨y, funext hy⟩
    simpa only [map_natCast, map_sub, map_pow] using map_dvd (Signal.C (X := X)) h
  · intro P
    have hp : (v.resPrime.val : ℝ) ≠ 0 := by exact_mod_cast v.resPrime.property.ne_zero
    rw [PL.rescale_apply, mul_div_cancel₀ _ hp, Nat.cast_smul_eq_nsmul]

namespace Activation.Sensors

open OAI.NumberTheory.Transcendence.Tensor (Plane)

lemma Has.frobTag {S : Sensors (𝓞 K) L} {z : L → 𝓞 K} {t : Tent}
    (V : View Plane L) (hf : IsFrob v g) (h : S.Has (g • z) t) :
    ((S.map v.toWhole).bose V).Tag v.resPrime.val 1 (Signal.C (v.toWhole ∘ z))
      (t.mask.profile.rescale v.resPrime.val) :=
  frobTag_aux hf ((h.map _).read V)

end Activation.Sensors
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Low_Test
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_finite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_nonempty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Digit.instDecidableLow _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Digit.instFinite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Digit.instFintype _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instSigmaFinitePlaneRadial _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.powers_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.lin_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.lin_unit _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_toPL _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.equiv_mk _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.red_β _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.res_repOne _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.res_α _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData.loweredDual_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_dual _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pricing.adjust_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Band.carrier_single _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralAlgebra.not_pass _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralAlgebra.pass_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralAlgebra.pass_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralAlgebra.spec_neg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralAlgebra.spec_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.center_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.comap_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.comap_encode _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.comap_id _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copies_empty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copies_le_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copies_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copy_const _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copy_le_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.expand_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.has_const _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.join_const _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.join_le_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.map_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.map_id _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_finset_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.separates_map_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_layout _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_map _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.finPlaceEquiv_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_append _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_cons _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_nil _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_twist _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_id _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_mul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_one _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_uniformizer _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Idele.count_ideal _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subgroup_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subring_fin _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Arith.fin_mem_places _root_.OAI.NumberTheory.Transcendence.Artin.mem_above _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Invoking the tag test

Here we verify the hypothesis of transfer at an eligible horizontal coordinate
μ, i.e. when pμ is near some ℓ in the trimmed band. Given a spectral algebra
respecting certified tags at the gap μ · 3/4, we obtain a tag test by:

* dilating momenta, taking that coordinate to 1 and gap to 3/4;
* twisting reduction by inverse Frobenius.

The second step is crucial: we now get exactly the needed first tags for
the lows from their sensor installations using the Frobenius congruence.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open Momentum Filter Topology in
/-- Evaluate a horizontal profile at a momentum with finite
horizontal coordinate. -/
lemma PL.eval_horizontal (f : PL) {g : ℝ → ℝ} (cg : Continuous g)
    (h : ∀ x, f x = g (x 0)) {P : Momentum} {s : ℝ} (hs : P.s = s) :
    f.eval P = g s := by
  have ht : Tendsto (fun Q : Momentum => Q.s.toReal) (𝓝 P) (𝓝 s) := by
    simpa [Function.comp_def, hs] using
      (EReal.tendsto_toReal (a := P.s) (by simp [hs]) (by simp [hs])).comp
        (continuous_s.tendsto P)
  refine tendsto_nhds_unique_of_frequently_eq (f.continuous_eval.tendsto P)
    (((continuous_coe_real_ereal.comp cg).tendsto s).comp ht)
    ((mem_closure_iff_frequently.mp (denseRange_of P)).mono ?_)
  rintro _ ⟨x, rfl⟩
  simp [h]

namespace Activation.LowSensors

open Momentum Primes Real NumberField IsLocalRing
open OAI.NumberTheory.Transcendence.Arith (FinPlace)
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {K : Type} [Field K] [NumberField K]
variable {Q : DigitPrime K} {sa : ScaleParams} {s : Scale Q.q sa}
variable {E : Type} {S : Sensors (𝓞 K) E} {v : FinPlace K} {h : Gal(K/ℚ)}
variable {μ ℓ ρ : ℝ}

private lemma dilate_gap (hμ : 0 < μ) {u : Plane} {P : Momentum}
    (hp : ((3 / 4 : ℝ) : EReal) < P.coord u) :
    (↑(μ * (3 / 4)) : EReal) < (dilation hμ P).coord u := by
  rw [coord_dilation, ← scaleE_coe hμ, OrderIso.lt_iff_lt]
  exact hp

private lemma coord_dest {P : Momentum} {t : ℝ} (hs : P.s = t) (a : Low Q E) :
    P.coord a.dest = ↑(a.v * t) := by
  have haxis : axis = EuclideanSpace.single 0 1 := by
    ext i; fin_cases i <;> simp
  rw [Low.dest, coord_smul, haxis, ← Momentum.s, hs, EReal.coe_mul]

private lemma q_ne (hv : s.m < v.resPrime.val) :
    (Q.q : ResidueField v.whole) ≠ 0 := by
  rw [← map_natCast (residue v.whole), ← map_natCast v.toWhole]
  rw [Ne, v.residue_toWhole_eq_zero, v.natCast_mem]
  have hq : Q.q ≤ s.m := by
    rw [s.m_pow]
    simpa using Nat.pow_le_pow_right Q.prime_q.pos (show 1 ≤ s.u from s.u_pos)
  exact Nat.not_dvd_of_pos_of_lt Q.prime_q.pos (hq.trans_lt hv)

/-- First-tag certificate reaching the depth required by the low
condition of the tag test, after undoing momentum normalization. -/
private lemma first (hf : IsFrob v h⁻¹) (V : View Plane E)
    {a : Low Q E} (hr : Reaches S a ρ)
    (hμ : 0 < μ) (hℓ : 0 < ℓ)
    (hd : |log (v.resPrime.val * μ) - log ℓ| ≤ ρ)
    {P : Momentum} {x : ℝ} (hs : P.s = x) (hx : ℓ * x ∈ a.S.carrier) :
    ∃ f, ((S.map v.toWhole).bose V).Tag v.resPrime.val 1
        (Signal.C (v.toWhole ∘ (h • a.x))) f ∧
      (dilation hμ P).coord a.dest ≤ f.eval (dilation hμ P) := by
  -- The sensor will be evaluated at p μ x, close to ℓ x.
  let p : ℝ := v.resPrime.val
  have hp : 0 < p := Nat.cast_pos.mpr v.resPrime.property.pos
  have hx' := pos_of_mul_pos_right (a.S.pos_of_mem hx) hℓ.le
  have hd' : |log (p * (μ * x)) - log (ℓ * x)| ≤ ρ := by
    rw [← mul_assoc, log_mul (mul_pos hp hμ).ne' hx'.ne',
      log_mul hℓ.ne' hx'.ne', add_sub_add_right_eq_sub]
    exact hd
  obtain ⟨t, ht, hw⟩ := hr _ hx _ (mul_pos hp (mul_pos hμ hx')) hd'
  refine ⟨_, Sensors.Has.frobTag (t := t) V hf (by simpa using ht), ?_⟩
  -- Its profile rescaled by p reaches the destination.
  have hs' : (dilation hμ P).s = ↑(μ * x) := by
    rw [Momentum.s, coord_dilation, ← Momentum.s, hs, scaleE_coe]
  rw [coord_dest hs' a, PL.eval_horizontal _ (g := fun s => t.W (p * s) / p)
    (by fun_prop) (by simp [p]) hs', EReal.coe_le_coe_iff, le_div_iff₀' hp, mul_left_comm]
  exact hw

/-- The inverse Frobenius twist of each output passes the top tag
at an eligible momentum in any spectral algebra as in transfer. -/
lemma pass [Finite E] {ι : Type} [Fintype ι] {n C : ℕ}
    {V : View Plane E} {lows : ι → Low Q E} {y : Fin n → E → 𝓞 K}
    (ha : Admissible Q s C V lows y) (hr : ∀ i, Reaches S (lows i) ρ)
    (j : Fin n) (hf : IsFrob v h⁻¹) (hv : s.m < v.resPrime.val)
    {P : Momentum} (hs : P.s = μ) (hμ : 0 < μ)
    (hℓ : ℓ ∈ s.core.carrier) (hd : |log (v.resPrime.val * μ) - log ℓ| ≤ ρ)
    (A : SpectralAlgebra (ResidueField v.whole) s.m)
    (φ : (E → ResidueField v.whole) →ₐ[ResidueField v.whole] A)
    (hφ : ∀ (z : E → v.whole) (i : ℕ) (f : PL),
      ((S.map v.toWhole).bose V).Tag v.resPrime.val i (Signal.C z) f →
      ∀ P', ↑(μ * (3 / 4)) < f.eval P' → A.Pass i (φ (residue _ ∘ z)) P') :
    A.Pass s.m (φ (residue _ ∘ v.toWhole ∘ (h • y j))) P := by
  let red := residue v.whole
  let test : TagTest Q s (A.normalize hμ) E :=
    { red := red.comp (v.toWhole.comp (MulSemiringAction.toRingHom _ _ h))
      φ := φ
      q_ne := q_ne hv
      l := ℓ
      mem := hℓ }
  suffices test.Good V lows by
    obtain ⟨P₀, rfl⟩ := (dilation hμ).surjective P
    have h₀ : P₀.s = 1 := by
      apply (scaleE hμ).injective
      rw [Momentum.s, ← coord_dilation, ← Momentum.s, hs, ← EReal.coe_one,
        scaleE_coe, mul_one]
    exact ha.tag test this j P₀ h₀
  constructor
  · -- Lift residue functions into the local valuation ring, preserving holdings.
    intro u x hx P' hgap
    obtain ⟨r, hr'⟩ := (show Function.Surjective red from residue_surjective).hasRightInverse
    rw [show x = red ∘ (r ∘ x) from funext fun e => (hr' _).symm]
    apply hφ (r ∘ x) _ (Pair.pl ⟨u, 0⟩)
    · exact .read (.tap (.holds (hx.map r)))
    · simpa using dilate_gap hμ hgap
  · intro i P' x hs' hx hgap
    obtain ⟨f, ht, hw⟩ := first hf V (hr i) hμ (s.core.pos_of_mem hℓ) hd hs' hx
    exact hφ _ _ f ht _ ((dilate_gap hμ hgap).trans_le hw)

end Activation.LowSensors
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Low_Final
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Digit.instDecidableLow _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Digit.instFinite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Digit.instFintype _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.powers_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.lin_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.lin_unit _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_toPL _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.equiv_mk _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.red_β _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.res_repOne _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.res_α _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Band.carrier_single _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralAlgebra.not_pass _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralAlgebra.pass_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralAlgebra.pass_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralAlgebra.spec_neg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralAlgebra.spec_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.center_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.comap_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.comap_encode _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.comap_id _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copies_empty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copies_le_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copies_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copy_const _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copy_le_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.expand_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.has_const _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.join_const _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.join_le_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.map_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.map_id _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_finset_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.separates_map_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_layout _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_map _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.finPlaceEquiv_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_twist _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_id _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_mul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_one _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_uniformizer _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Idele.count_ideal _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subgroup_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subring_fin _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Arith.fin_mem_places _root_.OAI.NumberTheory.Transcendence.Artin.mem_above _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Low sensors: conclusion

The low sensors give both coverage and, via transfer, the initial
activation tags to be used by the high sensors. Installation cost and
archimedean expenses satisfy the promised bounds by tuning resolution.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors

open Momentum Primes Real Set NumberField IsLocalRing
open OAI.NumberTheory.Transcendence.Tensor (Plane)

/-- Tag-m certificate by transfer (r:eligible). -/
private lemma eligible (tr : Transfer.Theorem)
    {K : Type} [Field K] [NumberField K]
    {Q : DigitPrime K} {sa : ScaleParams} {s : Scale Q.q sa}
    {E ι : Type} [Finite E] [Fintype ι] {n C : ℕ}
    {V : View Plane E} {lows : ι → Low Q E} {y : Fin n → E → 𝓞 K}
    (ha : Admissible Q s C V lows y)
    {S : Sensors (𝓞 K) E} {ρ : ℝ} (hρ : 0 < ρ)
    (hr : ∀ i, Reaches S (lows i) ρ)
    (h : Gal(K/ℚ)) (j : Fin n) :
    High.Eligible s h⁻¹ V S (h • y j) := by
  intro T hT
  refine ⟨ρ, hρ, ?_⟩
  intro v hf hv x hx hℓ
  -- Compact target strip: horizontal coordinate log-close to x
  let I := Icc (exp (log x - ρ)) (exp (log x + ρ))
  let D := Momentum.s ⁻¹' ((fun μ : ℝ => (μ : EReal)) '' I)
  have hc : IsCompact D :=
    ((isCompact_Icc.image continuous_coe_real_ereal).isClosed.preimage continuous_s).isCompact
  let μ (P : Momentum) := P.s.toReal
  have hs : ∀ P ∈ D, P.s = μ P ∧ 0 < μ P ∧ |log (μ P) - log x| ≤ ρ := by
    rintro P ⟨u, hu, e⟩
    unfold μ
    rw [← e, EReal.toReal_coe]
    exact ⟨rfl, mem_log_Icc.mp hu⟩
  have cμ : ContinuousOn μ D := by
    refine EReal.continuousOn_toReal.comp continuous_s.continuousOn ?_
    rintro P ⟨u, -, e⟩
    rw [← e]
    simp
  -- Transfer with gap μ · 3/4
  let gap := fun P => μ P * (3 / 4)
  have hgap (P) (hP : P ∈ D) : 0 < gap P := mul_pos (hs P hP).2.1 (by norm_num)
  apply Bose.VTag.mono (req := fun f => ∀ P ∈ D, ↑(gap P) < f.eval P)
  · refine tr ((T.map v.toWhole).bose V) (residue v.whole) residue_surjective
      (v.resPrime_dvd_whole hf.1) (v.toWhole ∘ (h • y j)) (le_refl s.m)
      D hc gap (cμ.mul continuousOn_const) hgap ?_
    intro P hP
    obtain ⟨he, hp, hd⟩ := hs P hP
    refine pass ha (fun i => (hr i).mono hT) j hf hv he hp hℓ ?_
    have hn : (v.resPrime.val : ℝ) ≠ 0 := by exact_mod_cast v.resPrime.property.ne_zero
    simpa only [mul_comm x, log_mul hn hp.ne', log_mul hn hx.ne', add_sub_add_left_eq_sub]
      using hd
  · intro f hf' Y hY hd
    have := hf' (of Y) ⟨_, mem_log_Icc.mpr ⟨hY, hd⟩, (of_s Y).symm⟩
    simpa only [PL.eval_of, gap, μ, of_s, EReal.toReal_coe, EReal.coe_le_coe_iff,
      mul_comm (Y 0)] using this.le

private lemma ample {n m b : ℝ} (hn : 0 ≤ n) (hm : 1 ≤ m) (hb : 2 ≤ b) :
    b ^ 2 * (n * (m ^ 2 * b ^ 50)) + n ≤ n * (m ^ 2 * b ^ 60) := by
  have hb' : 1 ≤ b := by linarith
  calc
    _ = n * (m ^ 2 * b ^ 52 + 1) := by ring
    _ ≤ n * (m ^ 2 * b ^ 52 * 2) := by
      rw [mul_two]
      gcongr
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm) (one_le_pow₀ hb')
    _ ≤ n * (m ^ 2 * b ^ 52 * b ^ 8) := by
      gcongr
      exact hb.trans (le_self_pow₀ hb' (by decide))
    _ = _ := by ring

/-- Low sensor law from transfer, sensor and mask results. -/
theorem law_q846_oai [Sensors.Law] [Mask.Law] (tr : Transfer.Theorem) : Law := by
  intro K _ _ Q sa C
  filter_upwards [Scale.tendsto_b_real.eventually
    (Resolution.eventually_tuned (log Q.q) (sa.J * C))] with s hs
  obtain ⟨r, ht⟩ := hs
  have ht' : r.Tuned (log Q.q) ((s.m : ℝ) ^ C) s.b := by
    rw [s.m_eq, Nat.cast_pow, ← pow_mul]
    exact ht
  intro A _ P E ι _ _ _ n V lows y ha
  have hρ := pow_pos r.pos 2
  exact ⟨r.sensors lows, Resolution.cost ht' ha.low P,
    Resolution.charged ht' ha.low P
      (ample (Nat.cast_nonneg n) (by exact_mod_cast s.m_pos) ht'.large),
    fun i => (r.reaches lows i).covers hρ.le,
    eligible tr ha hρ (r.reaches lows)⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors
end

theorem solution : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors.law_q846_oai := @OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors.law_q846_oai
