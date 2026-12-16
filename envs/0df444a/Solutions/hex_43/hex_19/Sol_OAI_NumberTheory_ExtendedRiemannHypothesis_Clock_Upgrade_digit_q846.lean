-- Prove2me | solution 1 for OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.digit_q846
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T16:36:07.378083+00:00
-- url     : https://prove2.me/submissions/dcf12cd8-ce63-45d6-8a21-af4f1aaec75b

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Subgroup.Defs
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
import Mathlib.Data.ZMod.Basic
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
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.WithTop
import Definitions.hex_1b.hex_1e.Def_OAIQ846ER035
import Definitions.hex_bf.hex_90.Def_OAIQ846ER038
import Theorems.hex_cd.hex_de.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Clock_Upgrade_Batch_correct_q846
import Theorems.hex_08.hex_d3.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Clock_Upgrade_Size_ec11169_4270_1_1581_q846
import Theorems.hex_9d.hex_3a.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Clock_Upgrade_Size_ec11169_4270_1_1623_q846
import Theorems.hex_6f.hex_34.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Clock_Upgrade_eventually_size_q846

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Transfer_SpectralAlgebra
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Working with virtual spectral algebras

Basic API for the algebra axioms (`SpectralAlgebra`, r:axioms).
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralAlgebra

open Set

variable {k : Type} [Field k] {m : ℕ} (A : SpectralAlgebra k m)
  {x y : A} {i j : ℕ} {P : Momentum}

lemma pass_sum {ι : Type*} {s : Finset ι} {f : ι → A}
    (h : ∀ u ∈ s, A.Pass i (f u) P) : A.Pass i (∑ u ∈ s, f u) P :=
  Finset.sum_induction f (A.Pass i · P)
    (fun a b ha hb hp => (A.spec_add i a b hp).elim ha hb)
    (A.pass_zero _ _) h

lemma pass_tau (x : A) (P : Momentum) : A.Pass (A.tau x P) x P :=
  open scoped Classical in Nat.findGreatest_spec (P := (A.Pass · x P))
    (Nat.zero_le m) (A.pass_bot x P)

variable {A}

lemma Pass.of_le (h : A.Pass j x P) (hle : i ≤ j) : A.Pass i x P :=
  fun hp => h (A.spec_mono hle hp)

variable (A)

lemma tau_lt (h : P ∈ A.spec i x) : A.tau x P < i :=
  lt_of_not_ge fun hle => (A.pass_tau x P).of_le hle h

/-- Failure of tag `i` on a product is witnessed by a momentum splitting across which
the factors' passed tags would be inadequate to force it. -/
lemma spec_mul (h : P ∈ A.spec i (x * y)) :
    ∃ X ∈ A.spec m x, ∃ Y ∈ A.spec m y,
      X.SumsTo Y P ∧ max (A.tau x X) (A.tau y Y) < i ∧
      (X ≠ 0 ∨ Y ≠ 0 → A.tau x X + A.tau y Y < i) := by
  obtain ⟨X,Y,a,b,hp,hx,hy,ha,hb,hadd⟩ := A.product h
  have hxa := Nat.lt_succ_iff.mp (A.tau_lt hx)
  have hyb := Nat.lt_succ_iff.mp (A.tau_lt hy)
  exact ⟨_, A.spec_subset_last _ hx, _, A.spec_subset_last _ hy, hp,
    by omega, fun hn => (add_le_add hxa hyb).trans_lt (hadd hn)⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralAlgebra
end
end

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

lemma map₂ (hx : V.Holds s x) (hy : V.Holds s y) (f : X → Y → Z) :
    V.Holds s (fun e => f (x e) (y e)) :=
  (hx.pair hy).map (fun z => f z.1 z.2)

end Holds

namespace HoldsOn
variable {S : Set Plane}

lemma map₂ (hx : V.HoldsOn S x) (hy : V.HoldsOn S y) (f : X → Y → Z) :
    V.HoldsOn S (fun e => f (x e) (y e)) :=
  fun s hs => (hx s hs).map₂ (hy s hs) f

lemma pull_center {f : E' → E} {W : View Plane E'}
    (hx : V.center.HoldsOn S x) (h : V.comap f ≤ W.center) :
    W.center.HoldsOn S (fun e => x (f e)) :=
  fun _ hs => (hx _ hs).pull_center h

end HoldsOn

end View
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_PL_Basic
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_finite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_nonempty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_toPL _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData.loweredDual_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideFacet_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideFacet_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_neg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_pair _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_smul _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_dual _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pricing.adjust_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_append _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_cons _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_nil _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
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

namespace Pair
variable (p q : Pair) (r : ℝ)

lemma homog (h : p.b = 0) : p.pl.Homog := by
  intro a _ P
  simp [apply_def, h, real_inner_smul_right]

end Pair

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_Geometry_Base
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_toPL _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.cell_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Centered polytopes

Instance and API patterns after Mathlib (notably Analysis/Convex/Body.lean,
Paul A. Reichert 2022, Apache 2.0).

A `Cell` is a plane polytope containing 0; ordered by inclusion.
`Cell.hull s` always includes zero; `Cell.vertices` is a canonical generating
set (all extreme points, not necessarily including zero).

Addition is Minkowski sum, supremum is convex hull of union,
and scalar multiplication (all real scalars) is scaling from 0.
Intersection will be provided separately.
-/

section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor
open scoped Pointwise NNReal Classical

namespace Cell

variable (K L : Cell)

/-! ### Vertices -/

/-! ### Radius -/

/-! ### Supremum and bottom -/

/-! ### Cells generated by finite sets -/

lemma hull_le {s : Finset Plane} {K : Cell} : hull s ≤ K ↔ ∀ x ∈ s, x ∈ K :=
  ⟨fun h _ hx => h (mem_hull hx),
   fun h => convexHull_min (Set.insert_subset K.zero_mem fun _ => h _) K.convex⟩

@[simp] lemma hull_vertices : hull K.vertices = K :=
  le_antisymm (hull_le.mpr fun _ hx => K.vertices_subset hx)
    ((K.vertices_subset_iff (hull _).convex).mp (fun _ hx => mem_hull hx))

@[simp] lemma seg_le {x : Plane} {K : Cell} : seg x ≤ K ↔ x ∈ K := by
  show hull {x} ≤ K ↔ x ∈ K
  rw [hull_le]; simp

@[simp] lemma seg_zero : seg 0 = 0 := le_antisymm (by simp) (Cell.zero_le _)

/-! ### Minkowski sum and dilation -/

end Cell

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Comparison_LowSignal
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.instFiniteSpace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

namespace LowOK
variable [Fintype ι] {lows : ι → Low Q E} {V : View Plane E} {M B : ℝ} {n : ℕ}

lemma mono (h : LowOK V n lows M B) {M' B' : ℝ} (hM : M ≤ M') (hB : B ≤ B') :
    LowOK V n lows M' B' where
  holds := h.holds
  budget := h.budget.trans (by gcongr)
  card := h.card.trans (by gcongr)
  v_le i := (h.v_le i).trans hB
  inv_s_le i := (h.inv_s_le i).trans hB
  card_S_le i := (h.card_S_le i).trans hB

/-- Extend the estimates after pulling back low signals to any extended label context. -/
lemma pull (h : LowOK V n lows M B) {E' : Type} {f : E' → E} {W : View Plane E'}
    (hw : V.comap f ≤ W.center) :
    LowOK W n (fun i => (lows i).comap f) M B where
  holds i := (h.holds i).pull_center hw
  budget := h.budget
  card := h.card
  v_le := h.v_le
  inv_s_le := h.inv_s_le
  card_S_le := h.card_S_le

end LowOK

namespace View

variable (V : View Plane E) [Finite ι] (lows : ι → Low Q E)

lemma le_withLows : V ≤ V.withLows lows :=
  le_sup_left

end View

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Read_Certificates
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.instFiniteSpace _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.seg_le _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.seg_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.center_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.comap_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.comap_encode _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.comap_id _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copies_empty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copies_le_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copies_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copy_const _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copy_le_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.expand_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.has_const _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.join_const _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.join_le_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.map_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.map_id _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_finset_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_layout_encode _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.separates_map_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_layout _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_map _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View
open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace

variable {E D : Type}

namespace Knows
variable {V : View Plane E} {q : ℕ}
  {G : Type} [AddCommGroup G] {x y : E → G} {f g h : Plane → ℝ}

lemma of_holds_single {a : Plane} (hx : V.center.Holds a x) :
    V.Knows q x (fun P => max ⟪a, P⟫ 0) :=
  .of_holds {a} (by simpa using hx) (by
    intro P
    rcases le_total ⟪a, P⟫ 0 with h | h
    · exact Or.inl (max_le h le_rfl)
    · exact Or.inr ⟨a, by simp, max_le le_rfl h⟩)

lemma sum {ι : Type*} {x : ι → E → G} {s : Finset ι}
    (hx : ∀ i ∈ s, V.Knows q (x i) f) :
    V.Knows q (∑ i ∈ s, x i) f :=
  s.sum_induction x (fun y => V.Knows q y f) (fun _ _ => Knows.add) zero hx

end Knows
end OAI.NumberTheory.ExtendedRiemannHypothesis.View
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Comparison_CoreTest
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.instCompactSpace _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.instT2Space _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.instFiniteSpace _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

/-- Restrict availability to base labels. -/
lemma Available.project (h : t.Available V) {W : View Plane F} {f : E → F}
    (hf : W.comap f ≤ V.center) : (t.project f).Available W :=
  fun _ _ hx _ hP => h (hx.pull_center hf) hP

end CoreTest
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Primes_Scale
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Digit.instDecidableLow _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Digit.instFinite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Digit.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

end Scale

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Comparison_DigitIndex
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.TagTest.project_l _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.TagTest.project_toCoreTest
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Digit index and precision

Scales use the integer parameter `b` in place of `m^ξ`, so no rounding
is needed for `N`. Precision and test depth as in a:digitprecision.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes

variable {q : ℕ} {sa : ScaleParams}

lemma Primes.Scale.N_le (s : Scale q sa) : (s.N : ℝ) ≤ (s.m : ℝ) ^ 3 := by
  rw [Scale.N, Nat.cast_mul, Nat.cast_pow, pow_succ' _ 2]
  gcongr
  exact s.b_le_m

namespace Digit

variable {s : Scale q sa}

variable (d : Digit s)

lemma r_low (h : d.low) : d.r = (s.m : ℝ) ^ 5 :=
  ite_eq_left h

lemma r_high (h : ¬ d.low) : d.r = s.N - (d.j : ℝ) + Real.log s.m :=
  ite_eq_right h

lemma r_lower : 1 + Real.log s.m ≤ d.r := by
  by_cases h : d.low
  · rw [d.r_low h]
    have hm : (1 : ℝ) ≤ s.m := by exact_mod_cast s.m_pos
    calc
      _ ≤ (s.m : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hm)]
      _ ≤ _ := le_self_pow₀ hm (by decide)
  · rw [d.r_high h]
    exact add_le_add_left
      (le_sub_iff_add_le.mpr (by rw [add_comm]; exact_mod_cast d.lt))
      _

lemma r_upper : d.r ≤ (s.m : ℝ) ^ 5 := by
  by_cases h : d.low
  · exact (d.r_low h).le
  rw [d.r_high h]
  have hm : (1 : ℝ) ≤ s.m := by exact_mod_cast s.m_pos
  calc
    _ ≤ (s.N : ℝ) := by
      have : (s.m : ℝ) ≤ d.j := by exact_mod_cast d.ge
      linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hm)]
    _ ≤ (s.m : ℝ) ^ 3 := s.N_le
    _ ≤ _ := pow_le_pow_right₀ hm (by decide)

lemma one_le_r : 1 ≤ d.r := by
  have hm : (1 : ℝ) ≤ s.m := by exact_mod_cast s.m_pos
  exact (le_add_of_nonneg_right (Real.log_nonneg hm)).trans d.r_lower

lemma r_pos : 0 < d.r := zero_lt_one.trans_le d.one_le_r

lemma R_upper : d.R ≤ (s.m : ℝ) ^ 100 := by
  rw [R, show (100 : ℕ) = 5 * 20 from rfl, pow_mul]
  exact pow_le_pow_left₀ d.r_pos.le d.r_upper _

lemma one_le_R : 1 ≤ d.R := one_le_pow₀ d.one_le_r

lemma R_pos : 0 < d.R := zero_lt_one.trans_le d.one_le_R

lemma one_le_log_R : 1 ≤ Real.log d.R := by
  -- `r ≥ 3/2`; already `r^3 > e`.
  have hm : (2 : ℝ) ≤ s.m := by exact_mod_cast s.m_ge
  have hlo := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
  have hr : (3 : ℝ) / 2 ≤ d.r := by
    linarith [Real.log_le_log (by norm_num) hm, d.r_lower]
  have hr' := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 3/2 by norm_num)
  rw [R, Real.log_pow]
  norm_num
  linarith [Real.log_le_log (by norm_num) hr]

end Digit
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Primes_Digit_Width
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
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

lemma zero : WidthLE (0 : R) h := by
  intro σ; simpa using (Real.exp_pos h).le

lemma one : WidthLE (1 : R) 0 := by
  intro σ; simp

lemma add (hx : WidthLE x h) (hy : WidthLE y k) :
    WidthLE (x + y) (max h k + Real.log 2) :=
  (hx.mono (le_max_left h k)).add_same (hy.mono (le_max_right h k))

variable {ι : Type*} {s : Finset ι} {f : ι → R}

lemma sum_of_le {u : ι → ℝ} (hf : ∀ i ∈ s, WidthLE (f i) (u i))
    (hs : ∑ i ∈ s, Real.exp (u i) ≤ Real.exp h) : WidthLE (∑ i ∈ s, f i) h := by
  intro σ
  rw [map_sum]
  exact (norm_sum_le_of_le _ (fun i hi => hf i hi σ)).trans hs

lemma sum_of_card (hf : ∀ i ∈ s, WidthLE (f i) h)
    (hs : s.card ≤ Real.exp k) : WidthLE (∑ i ∈ s, f i) (h + k) := by
  apply sum_of_le hf
  rw [Finset.sum_const, nsmul_eq_mul, Real.exp_add, mul_comm]
  exact mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le

end Semiring

section Ring

variable {R : Type*} [Ring R] {x y : R} {h k : ℝ}

lemma neg (hx : WidthLE x h) : WidthLE (-x) h := by
  intro σ
  rw [map_neg, norm_neg]
  exact hx σ

lemma sub (hx : WidthLE x h) (hy : WidthLE y k) :
    WidthLE (x - y) (max h k + Real.log 2) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

end Ring

end WidthLE

open NumberField

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Scl_Rules
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

local infix:70 " ⋆ₗ " => RealTerm.scale

-- The shape of the following lemmas is used by a light-weight rule parser.
section

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

theorem log_two_false :
    69 ⋆ₗ 1 < 100 ⋆ₗ L false 2 ∧ 100 ⋆ₗ L false 2 < 70 ⋆ₗ 1 := by
  simp [RealTerm.scale, L_eq, den]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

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

theorem nat_pow : ((m ^ n : ℕ):ℝ) = (m : ℝ) ^ n := Nat.cast_pow ..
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
-- module Solutions.OAIQ846ER.Transcendence_Arith_Scl_Search
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Search backend for `scl`

Input: guarded linear equalities and inequalities among real
quantities. Guards are also linear inequalities on those quantities.
Goal: derive a contradiction. We also add rules dynamically based on
the meaning of quantities (e.g., one is the log of another).

Algorithm overview:

* DPLL-style search, with a heuristic preference for saturating
  (finding consequences *without* case-splitting).
  The procedure is incomplete; it may not find the right cuts or
  may run out of resources.
* All the actual logical steps build (lazy) proofs. At a node, we want
  to prove False assuming all current branch literals. A new assumption
  may already give a conflict; there are also other possibilities, e.g.,
  no immediate effect, or triggering a wave of new inferences.
* `State.lp`: linear relaxation. We push unconditional facts (within
  the current branch) into the simplex engine; not the guarded clauses.
  We can check feasibility and get conflict proofs or a satisfying model
  (rational assignment). In particular this suffices for all the linear
  reasoning when there's no other structure.
* `infer`: exploit a rule for a new linear fact, forward when the guards
  are known, or backward when we can prove the negation of the conclusion
  and all guards but one. This uses an oracle (`prove?`: lookup, bounds,
  optionally LP entailment). Assertions to LP are implied by our problem
  and branch literals — *not* necessarily LP consequences of previous
  assertions.
* `State.known` / bounds: knowledge that should also hold in every model
  of the linear relaxation. We try to keep many guards resolved there
  because it's easier on the search. Much cheaper than making an LP query
  per guard, and more useful than just waiting for the model to suggest
  a cut on that guard. Interval propagation (`Bounds` below) is a
  workhorse.
* `Aliases`: direct equalities, also deriving equalities between
  logarithms by congruence.
* `lift`: when asserting a simple inequality, add a rule to lift it
  to logs (on the positive side). New assertions may in turn be lifted.
  E.g., an inequality on products of positives turns into an inequality
  on sums of logs; simplifying and lifting again might turn it into an
  inequality between logs-of-logs.
* `level`:
  1. Saturation loop (`State.step`) on interval bounds and deterministic
     rule propagation (watches for variables whose intervals/signs have
     changed). This doesn't call LP, so is fast and often incomplete.
  2. LP feasibility check. Try more deterministic inference (`eager`
     plugin and low-priority rules).
  3. The current model looks good so far. Find violated rules
     (`RuleViolated`) and run plugin producing suggested cuts by
     additional rules. Attempt deterministic propagation (`infer`)
     using LP queries as well, on a few high-priority cuts. Any new
     fact from such a propagation will cut off the model.
  4. Still stuck? Propose a case split on an unproved guard.
* `solve`: split and recurse if necessary. Conflict proofs come back
  with dependency information. If a branch wasn't used, we can prune.

Search parameters such as priorities and budget charges are heuristics
tuned to inequality problems from the project. Rank field on facts/rules:

* 0: primary; important also to lift. Through 3: used for cut generation,
  e.g., consider cancellations after lifting.
* 10: less useful for cuts; watch heuristic puts less emphasis on
  backward propagation.
* ≥100: don't watch.
* 200: flag to try after saturation (stored in `State.weak`).

The guardrails against excessive resource use are also heuristics.
-/

/-!
# Interval propagation

A fast but incomplete consequence procedure for the linear part.
We have hundreds of terms, and would like to know not just a feasible
assignment but the implied signs, to enable guarded rules. We propagate
explicit bounds on single variables (relative to our unit variable);
these are less sensitive to the choice of simplex basis.

This is a *finite* saturation: we limit the number of changes to
each endpoint. Sign improvements are prioritized.
-/

/-!
# Sparse echelon normal form

Used heuristically to select pairs of terms to relate, particularly
when they only come together after cancellation.
-/


/-!
# Search

A small search engine combining sparse linear real arithmetic with
guards and dynamic cut generation. All "known" facts carry proofs,
possibly depending on current case-split hypotheses.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl

section

section
variable (P : Prop) (a b : ℝ)

theorem revEq (f : P → a = b) (x : b < a) (p : P) : False := x.ne' (f p)
end

end

theorem eqComp (x y z : ℝ) (e : x = y) (f : y = z) : x = z := e.trans f

end OAI.NumberTheory.Transcendence.Arith.Scl
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Upgrade_Sizing
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

private theorem ec11169_2319_1_457 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

namespace Size

variable {Q : DigitPrime K} {s : Scale Q.q sa} {C : ℕ} (sz : Size Q s C)

section

variable {M : ℝ} (lo : 1000 * (Q.q : ℝ) ≤ M) (hi : M ≤ (s.m : ℝ) ^ C)

local notation "p" => sz.params lo hi

private theorem ec11169_3888_1_386 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17646288) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17646288) ec11169_3888_1_177 (ec11169_3888_1_384 K ec_h0 ec_h1 sa Q s C sz) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17646288) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17646288) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17646288) ec11169_3888_1_177 (ec11169_3888_1_384 K ec_h0 ec_h1 sa Q s C sz) d t :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 17646288) ec11169_3888_1_177 (ec11169_3888_1_384 K ec_h0 ec_h1 sa Q s C sz)

private theorem ec11169_3888_1_388 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17646288) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17646288) ec11169_3888_1_177 (ec11169_3888_1_384 K ec_h0 ec_h1 sa Q s C sz) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17646288) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17646288) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17646288) ec11169_3888_1_177 (ec11169_3888_1_384 K ec_h0 ec_h1 sa Q s C sz)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_3888_1_177 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 17646288) ec11169_3888_1_177 (ec11169_3888_1_384 K ec_h0 ec_h1 sa Q s C sz)

private theorem ec11169_3888_1_389 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17646288) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17646288) ec11169_3888_1_177 (ec11169_3888_1_384 K ec_h0 ec_h1 sa Q s C sz) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17646288) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17646288) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17646288) ec11169_3888_1_177 (ec11169_3888_1_384 K ec_h0 ec_h1 sa Q s C sz)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_3888_1_177 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 17646288) ec11169_3888_1_177 (ec11169_3888_1_384 K ec_h0 ec_h1 sa Q s C sz)

private theorem ec11169_3888_1_390 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17646288) ec11169_3888_1_177 (ec11169_3888_1_384 K ec_h0 ec_h1 sa Q s C sz) ec11169_3888_1_177 (ec11169_3888_1_384 K ec_h0 ec_h1 sa Q s C sz) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 17646288) ec11169_3888_1_177 (ec11169_3888_1_384 K ec_h0 ec_h1 sa Q s C sz)

private theorem ec11169_3888_1_392 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_3888_1_387 K ec_h0 ec_h1 sa Q s C sz) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_3888_1_387 K ec_h0 ec_h1 sa Q s C sz) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_3888_1_387 K ec_h0 ec_h1 sa Q s C sz) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec11169_3888_1_387 K ec_h0 ec_h1 sa Q s C sz)

private theorem ec11169_3888_1_396 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_3888_1_387 K ec_h0 ec_h1 sa Q s C sz) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_3888_1_387 K ec_h0 ec_h1 sa Q s C sz) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec11169_3888_1_387 K ec_h0 ec_h1 sa Q s C sz)

private theorem ec11169_3888_1_400 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_3888_1_387 K ec_h0 ec_h1 sa Q s C sz) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_3888_1_387 K ec_h0 ec_h1 sa Q s C sz) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_3888_1_387 K ec_h0 ec_h1 sa Q s C sz) (Nat.add k l) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec11169_3888_1_387 K ec_h0 ec_h1 sa Q s C sz)

private theorem ec11169_3888_1_406 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17646288) ec11169_3888_1_177 (ec11169_3888_1_384 K ec_h0 ec_h1 sa Q s C sz) ec11169_3888_1_173 (ec11169_3888_1_383 K ec_h0 ec_h1 sa Q s C sz) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_386 K ec_h0 ec_h1 sa Q s C sz ec11169_3888_1_173 (ec11169_3888_1_219 K ec_h0 ec_h1 sa Q s C sz) (ec11169_3888_1_383 K ec_h0 ec_h1 sa Q s C sz) (ec11169_3888_1_390 K ec_h0 ec_h1 sa Q s C sz)

private theorem ec11169_3888_1_407 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17646288) ec11169_3888_1_177 (ec11169_3888_1_384 K ec_h0 ec_h1 sa Q s C sz) ec11169_3888_1_169 (ec11169_3888_1_382 K ec_h0 ec_h1 sa Q s C sz) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_386 K ec_h0 ec_h1 sa Q s C sz ec11169_3888_1_169 (ec11169_3888_1_256 K ec_h0 ec_h1 sa Q s C sz) (ec11169_3888_1_382 K ec_h0 ec_h1 sa Q s C sz) (ec11169_3888_1_406 K ec_h0 ec_h1 sa Q s C sz)

private theorem ec11169_3888_1_409 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17646288) ec11169_3888_1_177 (ec11169_3888_1_384 K ec_h0 ec_h1 sa Q s C sz) ec11169_3888_1_164 (ec11169_3888_1_380 K ec_h0 ec_h1 sa Q s C sz) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_386 K ec_h0 ec_h1 sa Q s C sz ec11169_3888_1_164 (ec11169_3888_1_250 K ec_h0 ec_h1 sa Q s C sz) (ec11169_3888_1_380 K ec_h0 ec_h1 sa Q s C sz) (ec11169_3888_1_407 K ec_h0 ec_h1 sa Q s C sz)

private theorem ec11169_3888_1_412 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17646288) ec11169_3888_1_177 (ec11169_3888_1_384 K ec_h0 ec_h1 sa Q s C sz) ec11169_3888_1_160 (ec11169_3888_1_378 K ec_h0 ec_h1 sa Q s C sz) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_386 K ec_h0 ec_h1 sa Q s C sz ec11169_3888_1_160 (ec11169_3888_1_165 K ec_h0 ec_h1 sa Q s) (ec11169_3888_1_378 K ec_h0 ec_h1 sa Q s C sz) (ec11169_3888_1_409 K ec_h0 ec_h1 sa Q s C sz)

private theorem ec11169_3888_1_416 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17646288) ec11169_3888_1_177 (ec11169_3888_1_384 K ec_h0 ec_h1 sa Q s C sz) ec11169_3888_1_153 (ec11169_3888_1_377 K ec_h0 ec_h1 sa Q s C sz) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_386 K ec_h0 ec_h1 sa Q s C sz ec11169_3888_1_153 (ec11169_3888_1_60 K ec_h0 ec_h1 Q) (ec11169_3888_1_377 K ec_h0 ec_h1 sa Q s C sz) (ec11169_3888_1_412 K ec_h0 ec_h1 sa Q s C sz)

private theorem ec11169_3888_1_420 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17646288) ec11169_3888_1_177 (ec11169_3888_1_384 K ec_h0 ec_h1 sa Q s C sz) ec11169_3888_1_148 (ec11169_3888_1_375 K ec_h0 ec_h1 sa Q s C sz) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_386 K ec_h0 ec_h1 sa Q s C sz ec11169_3888_1_148 ec11169_3888_1_59 (ec11169_3888_1_375 K ec_h0 ec_h1 sa Q s C sz) (ec11169_3888_1_416 K ec_h0 ec_h1 sa Q s C sz)

private theorem ec11169_3888_1_426 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17646288) ec11169_3888_1_177 (ec11169_3888_1_384 K ec_h0 ec_h1 sa Q s C sz) ec11169_3888_1_147 (ec11169_3888_1_370 K ec_h0 ec_h1 sa Q s C sz) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_386 K ec_h0 ec_h1 sa Q s C sz ec11169_3888_1_147 (ec11169_3888_1_137 K ec_h0 ec_h1 sa Q s C sz) (ec11169_3888_1_370 K ec_h0 ec_h1 sa Q s C sz) (ec11169_3888_1_420 K ec_h0 ec_h1 sa Q s C sz)

private theorem ec11169_3888_1_431 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17646288) ec11169_3888_1_177 (ec11169_3888_1_384 K ec_h0 ec_h1 sa Q s C sz)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec11169_3888_1_10) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_3888_1_177 ec11169_3888_1_142) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_388 K ec_h0 ec_h1 sa Q s C sz ec11169_3888_1_142 ec11169_3888_1_10 (ec11169_3888_1_368 K ec_h0 ec_h1 sa Q s C sz) (ec11169_3888_1_426 K ec_h0 ec_h1 sa Q s C sz)

private theorem ec11169_3888_1_433 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17646288) ec11169_3888_1_177 (ec11169_3888_1_384 K ec_h0 ec_h1 sa Q s C sz) ec11169_3888_1_142 (ec11169_3888_1_368 K ec_h0 ec_h1 sa Q s C sz) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_386 K ec_h0 ec_h1 sa Q s C sz ec11169_3888_1_142 ec11169_3888_1_10 (ec11169_3888_1_368 K ec_h0 ec_h1 sa Q s C sz) (ec11169_3888_1_426 K ec_h0 ec_h1 sa Q s C sz)

private theorem ec11169_3888_1_434 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_3888_1_387 K ec_h0 ec_h1 sa Q s C sz) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec11169_3888_1_10)) (Nat.mul (nat_lit 6) ec11169_3888_1_251) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_396 K ec_h0 ec_h1 sa Q s C sz ec11169_3888_1_10 ec11169_3888_1_251 (nat_lit 6) (ec11169_3888_1_431 K ec_h0 ec_h1 sa Q s C sz)

private theorem ec11169_3888_1_438 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17646288) ec11169_3888_1_177 (ec11169_3888_1_384 K ec_h0 ec_h1 sa Q s C sz) ec11169_3888_1_140 (ec11169_3888_1_367 K ec_h0 ec_h1 sa Q s C sz) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_386 K ec_h0 ec_h1 sa Q s C sz ec11169_3888_1_140 (ec11169_3888_1_176 K ec_h0 ec_h1 sa Q s C sz) (ec11169_3888_1_367 K ec_h0 ec_h1 sa Q s C sz) (ec11169_3888_1_433 K ec_h0 ec_h1 sa Q s C sz)

private theorem ec11169_3888_1_439 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_3888_1_387 K ec_h0 ec_h1 sa Q s C sz) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec11169_3888_1_9) ec11169_3888_1_189 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_3888_1_387 K ec_h0 ec_h1 sa Q s C sz) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec11169_3888_1_24 ec11169_3888_1_9)) (Nat.add ec11169_3888_1_258 ec11169_3888_1_189) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_392 K ec_h0 ec_h1 sa Q s C sz ec11169_3888_1_24 ec11169_3888_1_9 ec11169_3888_1_258 ec11169_3888_1_189 (ec11169_3888_1_434 K ec_h0 ec_h1 sa Q s C sz)

private theorem ec11169_3888_1_444 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17646288) ec11169_3888_1_177 (ec11169_3888_1_384 K ec_h0 ec_h1 sa Q s C sz) ec11169_3888_1_134 (ec11169_3888_1_365 K ec_h0 ec_h1 sa Q s C sz) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_386 K ec_h0 ec_h1 sa Q s C sz ec11169_3888_1_134 (ec11169_3888_1_243 K ec_h0 ec_h1 sa Q s C sz) (ec11169_3888_1_365 K ec_h0 ec_h1 sa Q s C sz) (ec11169_3888_1_438 K ec_h0 ec_h1 sa Q s C sz)

private theorem ec11169_3888_1_448 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17646288) ec11169_3888_1_177 (ec11169_3888_1_384 K ec_h0 ec_h1 sa Q s C sz) ec11169_3888_1_125 (ec11169_3888_1_364 K ec_h0 ec_h1 sa Q s C sz) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_386 K ec_h0 ec_h1 sa Q s C sz ec11169_3888_1_125 (ec11169_3888_1_117 K ec_h0 ec_h1 sa Q s) (ec11169_3888_1_364 K ec_h0 ec_h1 sa Q s C sz) (ec11169_3888_1_444 K ec_h0 ec_h1 sa Q s C sz)

private theorem ec11169_3888_1_451 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17646288) ec11169_3888_1_177 (ec11169_3888_1_384 K ec_h0 ec_h1 sa Q s C sz) ec11169_3888_1_116 (ec11169_3888_1_359 K ec_h0 ec_h1 sa Q s C sz) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_386 K ec_h0 ec_h1 sa Q s C sz ec11169_3888_1_116 (ec11169_3888_1_171 K ec_h0 ec_h1 sa Q s) (ec11169_3888_1_359 K ec_h0 ec_h1 sa Q s C sz) (ec11169_3888_1_448 K ec_h0 ec_h1 sa Q s C sz)

private theorem ec11169_3888_1_455 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17646288) ec11169_3888_1_177 (ec11169_3888_1_384 K ec_h0 ec_h1 sa Q s C sz) ec11169_3888_1_111 (ec11169_3888_1_353 K ec_h0 ec_h1 sa Q s C sz) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_386 K ec_h0 ec_h1 sa Q s C sz ec11169_3888_1_111 (ec11169_3888_1_138 K ec_h0 ec_h1 sa Q s C sz) (ec11169_3888_1_353 K ec_h0 ec_h1 sa Q s C sz) (ec11169_3888_1_451 K ec_h0 ec_h1 sa Q s C sz)

private theorem ec11169_3888_1_462 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17646288) ec11169_3888_1_177 (ec11169_3888_1_384 K ec_h0 ec_h1 sa Q s C sz) ec11169_3888_1_105 (ec11169_3888_1_348 K ec_h0 ec_h1 sa Q s C sz) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_386 K ec_h0 ec_h1 sa Q s C sz ec11169_3888_1_105 (ec11169_3888_1_231 K ec_h0 ec_h1 sa Q s C sz) (ec11169_3888_1_348 K ec_h0 ec_h1 sa Q s C sz) (ec11169_3888_1_455 K ec_h0 ec_h1 sa Q s C sz)

private theorem ec11169_3888_1_466 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17646288) ec11169_3888_1_177 (ec11169_3888_1_384 K ec_h0 ec_h1 sa Q s C sz) ec11169_3888_1_101 (ec11169_3888_1_344 K ec_h0 ec_h1 sa Q s C sz) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_386 K ec_h0 ec_h1 sa Q s C sz ec11169_3888_1_101 (ec11169_3888_1_80 K ec_h0 ec_h1 sa Q s) (ec11169_3888_1_344 K ec_h0 ec_h1 sa Q s C sz) (ec11169_3888_1_462 K ec_h0 ec_h1 sa Q s C sz)

private theorem ec11169_3888_1_471 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17646288) ec11169_3888_1_177 (ec11169_3888_1_384 K ec_h0 ec_h1 sa Q s C sz) ec11169_3888_1_91 (ec11169_3888_1_339 K ec_h0 ec_h1 sa Q s C sz) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_386 K ec_h0 ec_h1 sa Q s C sz ec11169_3888_1_91 (ec11169_3888_1_128 K ec_h0 ec_h1 sa Q s) (ec11169_3888_1_339 K ec_h0 ec_h1 sa Q s C sz) (ec11169_3888_1_466 K ec_h0 ec_h1 sa Q s C sz)

private theorem ec11169_3888_1_475 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17646288) ec11169_3888_1_177 (ec11169_3888_1_384 K ec_h0 ec_h1 sa Q s C sz) ec11169_3888_1_89 (ec11169_3888_1_332 K ec_h0 ec_h1 sa Q s C sz) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_386 K ec_h0 ec_h1 sa Q s C sz ec11169_3888_1_89 (ec11169_3888_1_74 K ec_h0 ec_h1 sa Q s) (ec11169_3888_1_332 K ec_h0 ec_h1 sa Q s C sz) (ec11169_3888_1_471 K ec_h0 ec_h1 sa Q s C sz)

private theorem ec11169_3888_1_483 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17646288) ec11169_3888_1_177 (ec11169_3888_1_384 K ec_h0 ec_h1 sa Q s C sz) ec11169_3888_1_88 (ec11169_3888_1_293 K ec_h0 ec_h1 sa Q s C sz) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_386 K ec_h0 ec_h1 sa Q s C sz ec11169_3888_1_88 (ec11169_3888_1_172 K ec_h0 ec_h1 sa Q s) (ec11169_3888_1_293 K ec_h0 ec_h1 sa Q s C sz) (ec11169_3888_1_475 K ec_h0 ec_h1 sa Q s C sz)

private theorem ec11169_3888_1_486 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17646288) ec11169_3888_1_177 (ec11169_3888_1_384 K ec_h0 ec_h1 sa Q s C sz) ec11169_3888_1_78 (ec11169_3888_1_277 K ec_h0 ec_h1 sa Q s C sz) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_386 K ec_h0 ec_h1 sa Q s C sz ec11169_3888_1_78 (ec11169_3888_1_83 K ec_h0 ec_h1 sa Q s C sz) (ec11169_3888_1_277 K ec_h0 ec_h1 sa Q s C sz) (ec11169_3888_1_483 K ec_h0 ec_h1 sa Q s C sz)

private theorem ec11169_3888_1_493 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17646288) ec11169_3888_1_177 (ec11169_3888_1_384 K ec_h0 ec_h1 sa Q s C sz) ec11169_3888_1_67 ec11169_3888_1_228 :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_386 K ec_h0 ec_h1 sa Q s C sz ec11169_3888_1_67 (ec11169_3888_1_136 K ec_h0 ec_h1 sa Q s C sz) ec11169_3888_1_228 (ec11169_3888_1_486 K ec_h0 ec_h1 sa Q s C sz)

private theorem ec11169_3888_1_497 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17646288) ec11169_3888_1_177 (ec11169_3888_1_384 K ec_h0 ec_h1 sa Q s C sz) ec11169_3888_1_52 ec11169_3888_1_161 :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_386 K ec_h0 ec_h1 sa Q s C sz ec11169_3888_1_52 ec11169_3888_1_100 ec11169_3888_1_161 (ec11169_3888_1_493 K ec_h0 ec_h1 sa Q s C sz)

private theorem ec11169_3888_1_502 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17646288) ec11169_3888_1_177 (ec11169_3888_1_384 K ec_h0 ec_h1 sa Q s C sz) ec11169_3888_1_42 ec11169_3888_1_139 :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_386 K ec_h0 ec_h1 sa Q s C sz ec11169_3888_1_42 ec11169_3888_1_11 ec11169_3888_1_139 (ec11169_3888_1_497 K ec_h0 ec_h1 sa Q s C sz)

private theorem ec11169_3888_1_504 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17646288) ec11169_3888_1_177 (ec11169_3888_1_384 K ec_h0 ec_h1 sa Q s C sz)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec11169_3888_1_11) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_3888_1_177 ec11169_3888_1_42) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_388 K ec_h0 ec_h1 sa Q s C sz ec11169_3888_1_42 ec11169_3888_1_11 ec11169_3888_1_139 (ec11169_3888_1_497 K ec_h0 ec_h1 sa Q s C sz)

private theorem ec11169_3888_1_507 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17646288) ec11169_3888_1_177 (ec11169_3888_1_384 K ec_h0 ec_h1 sa Q s C sz)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec11169_3888_1_9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_3888_1_177 ec11169_3888_1_19) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_388 K ec_h0 ec_h1 sa Q s C sz ec11169_3888_1_19 ec11169_3888_1_9 ec11169_3888_1_98 (ec11169_3888_1_502 K ec_h0 ec_h1 sa Q s C sz)

private theorem ec11169_3888_1_508 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17646288) ec11169_3888_1_177 (ec11169_3888_1_384 K ec_h0 ec_h1 sa Q s C sz) ec11169_3888_1_19 ec11169_3888_1_98 :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_386 K ec_h0 ec_h1 sa Q s C sz ec11169_3888_1_19 ec11169_3888_1_9 ec11169_3888_1_98 (ec11169_3888_1_502 K ec_h0 ec_h1 sa Q s C sz)

private theorem ec11169_3888_1_509 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17646288) ec11169_3888_1_177 (ec11169_3888_1_384 K ec_h0 ec_h1 sa Q s C sz)) ec11169_3888_1_9 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_3888_1_177 ec11169_3888_1_19) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_389 K ec_h0 ec_h1 sa Q s C sz ec11169_3888_1_19 ec11169_3888_1_9 ec11169_3888_1_98 (ec11169_3888_1_502 K ec_h0 ec_h1 sa Q s C sz)

private theorem ec11169_3888_1_510 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_3888_1_387 K ec_h0 ec_h1 sa Q s C sz) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec11169_3888_1_11)) (Nat.mul (nat_lit 6) ec11169_3888_1_191) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_396 K ec_h0 ec_h1 sa Q s C sz ec11169_3888_1_11 ec11169_3888_1_191 (nat_lit 6) (ec11169_3888_1_504 K ec_h0 ec_h1 sa Q s C sz)

private theorem ec11169_3888_1_514 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17646288) ec11169_3888_1_177 (ec11169_3888_1_384 K ec_h0 ec_h1 sa Q s C sz)) ec11169_3888_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_3888_1_177 ec11169_3888_1_3) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_389 K ec_h0 ec_h1 sa Q s C sz ec11169_3888_1_3 ec11169_3888_1_12 ec11169_3888_1_63 (ec11169_3888_1_508 K ec_h0 ec_h1 sa Q s C sz)

private theorem ec11169_3888_1_516 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_3888_1_387 K ec_h0 ec_h1 sa Q s C sz) ec11169_3888_1_9 ec11169_3888_1_188 → @Eq Real ec11169_3888_1_9 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec11169_3888_1_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_3888_1_387 K ec_h0 ec_h1 sa Q s C sz) (Nat.add ec11169_3888_1_195 ec11169_3888_1_188) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_400 K ec_h0 ec_h1 sa Q s C sz (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec11169_3888_1_11) ec11169_3888_1_9 ec11169_3888_1_195 ec11169_3888_1_188 (ec11169_3888_1_510 K ec_h0 ec_h1 sa Q s C sz)

private theorem ec11169_3888_1_556 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_3888_1_387 K ec_h0 ec_h1 sa Q s C sz) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec11169_3888_1_24 ec11169_3888_1_9)) (Nat.add ec11169_3888_1_258 ec11169_3888_1_189) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_439 K ec_h0 ec_h1 sa Q s C sz (ec11169_3888_1_507 K ec_h0 ec_h1 sa Q s C sz)

private theorem ec11169_3888_1_558 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_3888_1_387 K ec_h0 ec_h1 sa Q s C sz) ec11169_3888_1_12 ec11169_3888_1_186 → @Eq Real ec11169_3888_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec11169_3888_1_24 ec11169_3888_1_9) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_3888_1_387 K ec_h0 ec_h1 sa Q s C sz) (Nat.add ec11169_3888_1_287 ec11169_3888_1_186) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_400 K ec_h0 ec_h1 sa Q s C sz (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec11169_3888_1_24 ec11169_3888_1_9) ec11169_3888_1_12 ec11169_3888_1_287 ec11169_3888_1_186 (ec11169_3888_1_556 K ec_h0 ec_h1 sa Q s C sz)

private theorem ec11169_3888_1_581 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C), @Eq Real ec11169_3888_1_9 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec11169_3888_1_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_3888_1_387 K ec_h0 ec_h1 sa Q s C sz) (Nat.add ec11169_3888_1_195 ec11169_3888_1_188) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_516 K ec_h0 ec_h1 sa Q s C sz (ec11169_3888_1_509 K ec_h0 ec_h1 sa Q s C sz)

private theorem ec11169_3888_1_582 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_3888_1_387 K ec_h0 ec_h1 sa Q s C sz) (Nat.add ec11169_3888_1_195 ec11169_3888_1_188) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_581 K ec_h0 ec_h1 sa Q s C sz (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 15625) (nat_lit 6) (nat_lit 5) ((by decide +kernel)))

private theorem ec11169_3888_1_591 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C), @Eq Real ec11169_3888_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec11169_3888_1_24 ec11169_3888_1_9) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_3888_1_387 K ec_h0 ec_h1 sa Q s C sz) (Nat.add ec11169_3888_1_287 ec11169_3888_1_186) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_558 K ec_h0 ec_h1 sa Q s C sz (ec11169_3888_1_514 K ec_h0 ec_h1 sa Q s C sz)

private theorem ec11169_3888_1_592 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_3888_1_387 K ec_h0 ec_h1 sa Q s C sz) (Nat.add ec11169_3888_1_287 ec11169_3888_1_186) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_591 K ec_h0 ec_h1 sa Q s C sz (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec11169_4270_1_91 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast Real Real.instNatCast ec11169_4270_1_46) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false ec11169_4270_1_46 (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec11169_4270_1_46

private theorem ec11169_4270_1_146 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 15625) (nat_lit 6) (nat_lit 5) ((by decide +kernel))

private theorem ec11169_4270_1_149 :
    ∀ (y : Real), @LE.le Real Real.instLE ec11169_4270_1_86 y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec11169_4270_1_86 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec11169_4270_1_86) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec11169_4270_1_86

private theorem ec11169_4270_1_163 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec11169_4270_1_102) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec11169_4270_1_102 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec11169_4270_1_102 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_4270_1_102 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16124) ec11169_4270_1_102

private theorem ec11169_4270_1_171 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec11169_4270_1_102) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec11169_4270_1_102 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec11169_4270_1_102 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 16124) ec11169_4270_1_102 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec11169_4270_1_102 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 16124) ec11169_4270_1_102

private theorem ec11169_4270_1_175 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec11169_4270_1_102) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec11169_4270_1_102 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec11169_4270_1_102 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_4270_1_102 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16124) ec11169_4270_1_102

private theorem ec11169_4270_1_180 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec11169_4270_1_102), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec11169_4270_1_102 s ec11169_4270_1_102 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16124) ec11169_4270_1_102

private theorem ec11169_4270_1_183 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (d : @OAI.NumberTheory.ExtendedRiemannHypothesis.Digit (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa s), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Digit.R (ec11169_4270_1_50 K ec_h0 ec_h1 Q) sa s d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (d : @OAI.NumberTheory.ExtendedRiemannHypothesis.Digit (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa s) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Digit.R_pos (ec11169_4270_1_50 K ec_h0 ec_h1 Q) sa s d

private theorem ec11169_4270_1_192 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (d : @OAI.NumberTheory.ExtendedRiemannHypothesis.Digit (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa s), @LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.Digit.R (ec11169_4270_1_50 K ec_h0 ec_h1 Q) sa s d) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale.m (ec11169_4270_1_50 K ec_h0 ec_h1 Q) sa s)) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (d : @OAI.NumberTheory.ExtendedRiemannHypothesis.Digit (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa s) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Digit.R_upper (ec11169_4270_1_50 K ec_h0 ec_h1 Q) sa s d

private theorem ec11169_4270_1_199 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec11169_4270_1_102) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec11169_4270_1_102 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec11169_4270_1_102 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16124) ec11169_4270_1_102

private theorem ec11169_4270_1_202 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec11169_4270_1_141 K ec_h0 ec_h1 sa Q s))) (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec11169_4270_1_141 K ec_h0 ec_h1 sa Q s)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Nat.cast Real Real.instNatCast (ec11169_4270_1_141 K ec_h0 ec_h1 sa Q s))) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec11169_4270_1_141 K ec_h0 ec_h1 sa Q s)

private theorem ec11169_4270_1_219 :
    ∀ (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_4270_1_135 → @LE.le Real Real.instLE ec11169_4270_1_135 c → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_4270_1_135

private theorem ec11169_4270_1_228 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 708920) ec11169_4270_1_159) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 708920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 708920) ec11169_4270_1_159 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 708920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 708920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 708920) ec11169_4270_1_159 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_4270_1_159 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 708920) ec11169_4270_1_159

private theorem ec11169_4270_1_243 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (d : @OAI.NumberTheory.ExtendedRiemannHypothesis.Digit (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa s), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec11169_4270_1_207 K ec_h0 ec_h1 sa Q s d))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_4270_1_207 K ec_h0 ec_h1 sa Q s d)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_4270_1_207 K ec_h0 ec_h1 sa Q s d) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec11169_4270_1_207 K ec_h0 ec_h1 sa Q s d))) (And (@LT.lt Real Real.instLT (ec11169_4270_1_207 K ec_h0 ec_h1 sa Q s d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec11169_4270_1_207 K ec_h0 ec_h1 sa Q s d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_4270_1_207 K ec_h0 ec_h1 sa Q s d) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec11169_4270_1_207 K ec_h0 ec_h1 sa Q s d))) (@LE.le Real Real.instLE (ec11169_4270_1_207 K ec_h0 ec_h1 sa Q s d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec11169_4270_1_207 K ec_h0 ec_h1 sa Q s d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (d : @OAI.NumberTheory.ExtendedRiemannHypothesis.Digit (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa s) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.false (ec11169_4270_1_207 K ec_h0 ec_h1 sa Q s d)

private theorem ec11169_4270_1_278 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 708920) ec11169_4270_1_159) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 708920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 708920) ec11169_4270_1_159 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 708920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 708920) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 708920) ec11169_4270_1_159 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 708920) ec11169_4270_1_159

private theorem ec11169_4270_1_281 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 708920) ec11169_4270_1_159) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 708920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 708920) ec11169_4270_1_159 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 708920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 708920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 708920) ec11169_4270_1_159 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_4270_1_159 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 708920) ec11169_4270_1_159

private theorem ec11169_4270_1_286 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 708920) ec11169_4270_1_159), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 708920) ec11169_4270_1_159 s ec11169_4270_1_159 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 708920) ec11169_4270_1_159

private theorem ec11169_4270_1_295 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 708920) ec11169_4270_1_159) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 708920) ec11169_4270_1_159 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 708920) ec11169_4270_1_159 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 708920) ec11169_4270_1_159 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 708920) ec11169_4270_1_159 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 708920) ec11169_4270_1_159

private theorem ec11169_4270_1_308 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) ((by decide +kernel)) ((by decide +kernel))

private theorem ec11169_4270_1_310 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_4270_1_135 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec11169_4270_1_135 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)

private theorem ec11169_4270_1_312 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec11169_4270_1_367 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_4270_1_304 K ec_h0 ec_h1 sa Q s C sz) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec11169_4270_1_304 K ec_h0 ec_h1 sa Q s C sz) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_4270_1_304 K ec_h0 ec_h1 sa Q s C sz) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec11169_4270_1_304 K ec_h0 ec_h1 sa Q s C sz) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec11169_4270_1_304 K ec_h0 ec_h1 sa Q s C sz) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_4270_1_304 K ec_h0 ec_h1 sa Q s C sz)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_4270_1_304 K ec_h0 ec_h1 sa Q s C sz) → @LE.le Real Real.instLE (ec11169_4270_1_304 K ec_h0 ec_h1 sa Q s C sz) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec11169_4270_1_304 K ec_h0 ec_h1 sa Q s C sz) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec11169_4270_1_304 K ec_h0 ec_h1 sa Q s C sz)

private theorem ec11169_4270_1_369 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_4270_1_237 K ec_h0 ec_h1 sa Q s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec11169_4270_1_237 K ec_h0 ec_h1 sa Q s) C)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec11169_4270_1_237 K ec_h0 ec_h1 sa Q s) C)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast C) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_4270_1_237 K ec_h0 ec_h1 sa Q s)))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec11169_4270_1_237 K ec_h0 ec_h1 sa Q s) C) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_4270_1_237 K ec_h0 ec_h1 sa Q s) → @LE.le Real Real.instLE (ec11169_4270_1_237 K ec_h0 ec_h1 sa Q s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast C) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec11169_4270_1_237 K ec_h0 ec_h1 sa Q s) C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false (ec11169_4270_1_237 K ec_h0 ec_h1 sa Q s) C).2

private theorem ec11169_4270_1_399 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec11169_4270_1_237 K ec_h0 ec_h1 sa Q s) C)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast C) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_4270_1_237 K ec_h0 ec_h1 sa Q s))) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) ↦ (ec11169_4270_1_369 K ec_h0 ec_h1 sa Q s C).2.1

private theorem ec11169_4270_1_433 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec11169_4270_1_125) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec11169_4270_1_125 Bool.false (nat_lit 1000000) (nat_lit 1) ec11169_4270_1_91

private theorem ec11169_4270_1_445 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast ec11169_4270_1_46) (@Nat.cast Real Real.instNatCast (ec11169_4270_1_50 K ec_h0 ec_h1 Q)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec11169_4270_1_46 (ec11169_4270_1_50 K ec_h0 ec_h1 Q) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.q_large K ec_h0 ec_h1 sa Q s C sz)

private theorem ec11169_4270_1_454 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec11169_4270_1_237 K ec_h0 ec_h1 sa Q s) ec11169_4270_1_68)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec11169_4270_1_68 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_4270_1_237 K ec_h0 ec_h1 sa Q s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_4270_1_237 K ec_h0 ec_h1 sa Q s) → @LE.le Real Real.instLE (ec11169_4270_1_237 K ec_h0 ec_h1 sa Q s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec11169_4270_1_237 K ec_h0 ec_h1 sa Q s) ec11169_4270_1_68) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec11169_4270_1_237 K ec_h0 ec_h1 sa Q s) ec11169_4270_1_68 ((by decide +kernel))).2.2

private theorem ec11169_4270_1_455 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_4270_1_304 K ec_h0 ec_h1 sa Q s C sz) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec11169_4270_1_304 K ec_h0 ec_h1 sa Q s C sz) ec11169_4270_1_64)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec11169_4270_1_304 K ec_h0 ec_h1 sa Q s C sz) ec11169_4270_1_64)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec11169_4270_1_64 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_4270_1_304 K ec_h0 ec_h1 sa Q s C sz)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_4270_1_304 K ec_h0 ec_h1 sa Q s C sz) → @LE.le Real Real.instLE (ec11169_4270_1_304 K ec_h0 ec_h1 sa Q s C sz) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec11169_4270_1_304 K ec_h0 ec_h1 sa Q s C sz) ec11169_4270_1_64) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ (ec11169_4270_1_367 K ec_h0 ec_h1 sa Q s C sz ec11169_4270_1_64 ((by decide +kernel))).2

private theorem ec11169_4270_1_467 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec11169_4270_1_304 K ec_h0 ec_h1 sa Q s C sz) ec11169_4270_1_64)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec11169_4270_1_64 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_4270_1_304 K ec_h0 ec_h1 sa Q s C sz))) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ (ec11169_4270_1_455 K ec_h0 ec_h1 sa Q s C sz).2.1

private theorem ec11169_4270_1_477 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec11169_4270_1_50 K ec_h0 ec_h1 Q)) (@Nat.cast Real Real.instNatCast (ec11169_4270_1_168 K ec_h0 ec_h1 sa Q s C sz)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (ec11169_4270_1_50 K ec_h0 ec_h1 Q) (ec11169_4270_1_168 K ec_h0 ec_h1 sa Q s C sz) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.q_le K ec_h0 ec_h1 sa Q s C sz)

private theorem ec11169_4270_1_549 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec11169_4270_1_58 ec11169_4270_1_475 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec11169_4270_1_58 ec11169_4270_1_475) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_4270_1_58 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec11169_4270_1_58 ec11169_4270_1_475

private theorem ec11169_4270_1_550 :
    ∀ (nw d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 351644) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 351644) ec11169_4270_1_59 (ec11169_4270_1_471 nw) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 351644) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 351644) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 351644) ec11169_4270_1_59 (ec11169_4270_1_471 nw)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_4270_1_59 d) :=
  fun (nw : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 351644) ec11169_4270_1_59 (ec11169_4270_1_471 nw)

private theorem ec11169_4270_1_551 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec11169_4270_1_58 ec11169_4270_1_475 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec11169_4270_1_58 ec11169_4270_1_475) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_4270_1_58 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec11169_4270_1_58 ec11169_4270_1_475

private theorem ec11169_4270_1_555 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec11169_4270_1_58 ec11169_4270_1_475 ec11169_4270_1_58 ec11169_4270_1_475 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec11169_4270_1_58 ec11169_4270_1_475

private theorem ec11169_4270_1_561 :
    ∀ (nw : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 351644) ec11169_4270_1_59 (ec11169_4270_1_471 nw) ec11169_4270_1_59 (ec11169_4270_1_471 nw) :=
  fun (nw : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 351644) ec11169_4270_1_59 (ec11169_4270_1_471 nw)

private theorem ec11169_4270_1_567 :
    ∀ (nw d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 351644) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 351644) ec11169_4270_1_59 (ec11169_4270_1_471 nw) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 351644) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 351644) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 351644) ec11169_4270_1_59 (ec11169_4270_1_471 nw)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_4270_1_59 d) :=
  fun (nw : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 351644) ec11169_4270_1_59 (ec11169_4270_1_471 nw)

private theorem ec11169_4270_1_571 :
    ∀ (nw : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_4270_1_545 nw) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_4270_1_545 nw) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_545 nw) (Nat.add k l) Bool.true :=
  fun (nw : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec11169_4270_1_545 nw)

private theorem ec11169_4270_1_588 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec11169_4270_1_578 K ec_h0 ec_h1 sa Q s C sz))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec11169_4270_1_578 K ec_h0 ec_h1 sa Q s C sz))) (ec11169_4270_1_578 K ec_h0 ec_h1 sa Q s C sz)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec11169_4270_1_578 K ec_h0 ec_h1 sa Q s C sz)

private theorem ec11169_4270_1_660 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec11169_4270_1_120 ec11169_4270_1_565 ec11169_4270_1_120 ec11169_4270_1_565 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 850232) ec11169_4270_1_120 ec11169_4270_1_565

private theorem ec11169_4270_1_662 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec11169_4270_1_120 ec11169_4270_1_565 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec11169_4270_1_120 ec11169_4270_1_565) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_4270_1_120 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 850232) ec11169_4270_1_120 ec11169_4270_1_565

private theorem ec11169_4270_1_664 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec11169_4270_1_120 ec11169_4270_1_565 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec11169_4270_1_120 ec11169_4270_1_565 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 850232) ec11169_4270_1_120 ec11169_4270_1_565

private theorem ec11169_4270_1_665 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec11169_4270_1_120 ec11169_4270_1_565 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec11169_4270_1_120 ec11169_4270_1_565) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_4270_1_120 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 850232) ec11169_4270_1_120 ec11169_4270_1_565

private theorem ec11169_4270_1_668 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec11169_4270_1_663 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec11169_4270_1_663 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec11169_4270_1_663

private theorem ec11169_4270_1_669 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nb : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_4270_1_37 nb) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_4270_1_589 K ec_h0 ec_h1 sa Q s C sz) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_4270_1_37 nb) (ec11169_4270_1_589 K ec_h0 ec_h1 sa Q s C sz))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_4270_1_37 nb) → @LE.le Real Real.instLE (ec11169_4270_1_589 K ec_h0 ec_h1 sa Q s C sz) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_4270_1_37 nb) (ec11169_4270_1_589 K ec_h0 ec_h1 sa Q s C sz)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec11169_4270_1_37 nb) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_4270_1_589 K ec_h0 ec_h1 sa Q s C sz) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_4270_1_37 nb) (ec11169_4270_1_589 K ec_h0 ec_h1 sa Q s C sz)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec11169_4270_1_37 nb) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec11169_4270_1_589 K ec_h0 ec_h1 sa Q s C sz) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_4270_1_37 nb) (ec11169_4270_1_589 K ec_h0 ec_h1 sa Q s C sz))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_4270_1_37 nb) → @LE.le Real Real.instLE (ec11169_4270_1_37 nb) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_4270_1_37 nb) (ec11169_4270_1_589 K ec_h0 ec_h1 sa Q s C sz)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_4270_1_589 K ec_h0 ec_h1 sa Q s C sz) → @LE.le Real Real.instLE (ec11169_4270_1_589 K ec_h0 ec_h1 sa Q s C sz) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_4270_1_37 nb) (ec11169_4270_1_589 K ec_h0 ec_h1 sa Q s C sz)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_4270_1_37 nb) (ec11169_4270_1_589 K ec_h0 ec_h1 sa Q s C sz)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_4270_1_37 nb) (ec11169_4270_1_589 K ec_h0 ec_h1 sa Q s C sz))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_4270_1_37 nb)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_4270_1_589 K ec_h0 ec_h1 sa Q s C sz)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_4270_1_37 nb) (ec11169_4270_1_589 K ec_h0 ec_h1 sa Q s C sz)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_4270_1_37 nb) (ec11169_4270_1_589 K ec_h0 ec_h1 sa Q s C sz))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_4270_1_37 nb)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_4270_1_589 K ec_h0 ec_h1 sa Q s C sz)))))))))) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nb : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec11169_4270_1_37 nb) (ec11169_4270_1_589 K ec_h0 ec_h1 sa Q s C sz)).2.2.2.2

private theorem ec11169_4270_1_673 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec11169_4270_1_663 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec11169_4270_1_663 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec11169_4270_1_663

private theorem ec11169_4270_1_675 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec11169_4270_1_663 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec11169_4270_1_663 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec11169_4270_1_663

private theorem ec11169_4270_1_678 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_4270_1_375 K ec_h0 ec_h1 sa Q s C sz)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_4270_1_304 K ec_h0 ec_h1 sa Q s C sz)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec11169_4270_1_375 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4270_1_304 K ec_h0 ec_h1 sa Q s C sz) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec11169_4270_1_304 K ec_h0 ec_h1 sa Q s C sz)).2

private theorem ec11169_4270_1_687 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec11169_4270_1_67 ec11169_4270_1_634 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec11169_4270_1_67 ec11169_4270_1_634) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_4270_1_67 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec11169_4270_1_67 ec11169_4270_1_634

private theorem ec11169_4270_1_689 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec11169_4270_1_67 ec11169_4270_1_634 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec11169_4270_1_67 ec11169_4270_1_634) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_4270_1_67 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec11169_4270_1_67 ec11169_4270_1_634

private theorem ec11169_4270_1_690 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec11169_4270_1_67 ec11169_4270_1_634 ec11169_4270_1_67 ec11169_4270_1_634 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec11169_4270_1_67 ec11169_4270_1_634

private theorem ec11169_4270_1_698 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec11169_4270_1_692 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec11169_4270_1_692 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec11169_4270_1_692

private theorem ec11169_4270_1_699 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec11169_4270_1_692 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec11169_4270_1_692 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec11169_4270_1_692

private theorem ec11169_4270_1_703 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec11169_4270_1_102 ec11169_4270_1_637 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec11169_4270_1_102 ec11169_4270_1_637) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_4270_1_102 d) :=
  ec11169_4270_1_175 ec11169_4270_1_637

private theorem ec11169_4270_1_704 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec11169_4270_1_102 ec11169_4270_1_637 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec11169_4270_1_102 ec11169_4270_1_637) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_4270_1_102 d) :=
  ec11169_4270_1_163 ec11169_4270_1_637

private theorem ec11169_4270_1_705 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec11169_4270_1_102 ec11169_4270_1_637 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec11169_4270_1_102 ec11169_4270_1_637 d t :=
  ec11169_4270_1_199 ec11169_4270_1_637

private theorem ec11169_4270_1_706 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec11169_4270_1_102 ec11169_4270_1_637 ec11169_4270_1_102 ec11169_4270_1_637 :=
  ec11169_4270_1_180 ec11169_4270_1_637

private theorem ec11169_4270_1_709 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec11169_4270_1_707 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec11169_4270_1_707 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec11169_4270_1_707

private theorem ec11169_4270_1_712 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec11169_4270_1_707 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec11169_4270_1_707 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec11169_4270_1_707

private theorem ec11169_4270_1_742 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec11169_4270_1_102 (ec11169_4270_1_685 K ec_h0 ec_h1 Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec11169_4270_1_102 (ec11169_4270_1_685 K ec_h0 ec_h1 Q)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_4270_1_102 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec11169_4270_1_175 (ec11169_4270_1_685 K ec_h0 ec_h1 Q)

private theorem ec11169_4270_1_746 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec11169_4270_1_102 (ec11169_4270_1_685 K ec_h0 ec_h1 Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec11169_4270_1_102 (ec11169_4270_1_685 K ec_h0 ec_h1 Q) d t :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec11169_4270_1_199 (ec11169_4270_1_685 K ec_h0 ec_h1 Q)

private theorem ec11169_4270_1_749 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec11169_4270_1_102 (ec11169_4270_1_685 K ec_h0 ec_h1 Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec11169_4270_1_102 (ec11169_4270_1_685 K ec_h0 ec_h1 Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_4270_1_102 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec11169_4270_1_163 (ec11169_4270_1_685 K ec_h0 ec_h1 Q)

private theorem ec11169_4270_1_753 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec11169_4270_1_102 (ec11169_4270_1_685 K ec_h0 ec_h1 Q) ec11169_4270_1_102 (ec11169_4270_1_685 K ec_h0 ec_h1 Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec11169_4270_1_180 (ec11169_4270_1_685 K ec_h0 ec_h1 Q)

private theorem ec11169_4270_1_754 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw nb : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_4270_1_40 nw) → @LE.le Real Real.instLE (ec11169_4270_1_691 K ec_h0 ec_h1 sa Q s C sz nb) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_4270_1_40 nw) (ec11169_4270_1_691 K ec_h0 ec_h1 sa Q s C sz nb)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec11169_4270_1_40 nw) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_4270_1_691 K ec_h0 ec_h1 sa Q s C sz nb) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_4270_1_40 nw) (ec11169_4270_1_691 K ec_h0 ec_h1 sa Q s C sz nb)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec11169_4270_1_40 nw) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec11169_4270_1_691 K ec_h0 ec_h1 sa Q s C sz nb) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_4270_1_40 nw) (ec11169_4270_1_691 K ec_h0 ec_h1 sa Q s C sz nb))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_4270_1_40 nw) → @LE.le Real Real.instLE (ec11169_4270_1_40 nw) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_4270_1_40 nw) (ec11169_4270_1_691 K ec_h0 ec_h1 sa Q s C sz nb)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_4270_1_691 K ec_h0 ec_h1 sa Q s C sz nb) → @LE.le Real Real.instLE (ec11169_4270_1_691 K ec_h0 ec_h1 sa Q s C sz nb) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_4270_1_40 nw) (ec11169_4270_1_691 K ec_h0 ec_h1 sa Q s C sz nb)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_4270_1_40 nw) (ec11169_4270_1_691 K ec_h0 ec_h1 sa Q s C sz nb)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_4270_1_40 nw) (ec11169_4270_1_691 K ec_h0 ec_h1 sa Q s C sz nb))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_4270_1_40 nw)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_4270_1_691 K ec_h0 ec_h1 sa Q s C sz nb)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_4270_1_40 nw) (ec11169_4270_1_691 K ec_h0 ec_h1 sa Q s C sz nb)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_4270_1_40 nw) (ec11169_4270_1_691 K ec_h0 ec_h1 sa Q s C sz nb))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_4270_1_40 nw)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_4270_1_691 K ec_h0 ec_h1 sa Q s C sz nb))))))))) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw nb : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec11169_4270_1_40 nw) (ec11169_4270_1_691 K ec_h0 ec_h1 sa Q s C sz nb)).2.2.2.2.2

private theorem ec11169_4270_1_763 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_4270_1_743 K ec_h0 ec_h1 Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_4270_1_743 K ec_h0 ec_h1 Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec11169_4270_1_743 K ec_h0 ec_h1 Q)

private theorem ec11169_4270_1_766 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw nb : Nat), And (@LE.le Real Real.instLE (ec11169_4270_1_40 nw) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_4270_1_691 K ec_h0 ec_h1 sa Q s C sz nb) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_4270_1_40 nw) (ec11169_4270_1_691 K ec_h0 ec_h1 sa Q s C sz nb)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec11169_4270_1_40 nw) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec11169_4270_1_691 K ec_h0 ec_h1 sa Q s C sz nb) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_4270_1_40 nw) (ec11169_4270_1_691 K ec_h0 ec_h1 sa Q s C sz nb))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_4270_1_40 nw) → @LE.le Real Real.instLE (ec11169_4270_1_40 nw) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_4270_1_40 nw) (ec11169_4270_1_691 K ec_h0 ec_h1 sa Q s C sz nb)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_4270_1_691 K ec_h0 ec_h1 sa Q s C sz nb) → @LE.le Real Real.instLE (ec11169_4270_1_691 K ec_h0 ec_h1 sa Q s C sz nb) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_4270_1_40 nw) (ec11169_4270_1_691 K ec_h0 ec_h1 sa Q s C sz nb)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_4270_1_40 nw) (ec11169_4270_1_691 K ec_h0 ec_h1 sa Q s C sz nb)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_4270_1_40 nw) (ec11169_4270_1_691 K ec_h0 ec_h1 sa Q s C sz nb))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_4270_1_40 nw)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_4270_1_691 K ec_h0 ec_h1 sa Q s C sz nb)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_4270_1_40 nw) (ec11169_4270_1_691 K ec_h0 ec_h1 sa Q s C sz nb)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_4270_1_40 nw) (ec11169_4270_1_691 K ec_h0 ec_h1 sa Q s C sz nb))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_4270_1_40 nw)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_4270_1_691 K ec_h0 ec_h1 sa Q s C sz nb)))))))) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw nb : Nat) ↦ (ec11169_4270_1_754 K ec_h0 ec_h1 sa Q s C sz nw nb).2

private theorem ec11169_4270_1_770 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_4270_1_743 K ec_h0 ec_h1 Q) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_4270_1_743 K ec_h0 ec_h1 Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec11169_4270_1_743 K ec_h0 ec_h1 Q)

private theorem ec11169_4270_1_777 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec11169_4270_1_195 ec11169_4270_1_688 ec11169_4270_1_195 ec11169_4270_1_688 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 55670000) ec11169_4270_1_195 ec11169_4270_1_688

private theorem ec11169_4270_1_780 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec11169_4270_1_195 ec11169_4270_1_688 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec11169_4270_1_195 ec11169_4270_1_688 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 55670000) ec11169_4270_1_195 ec11169_4270_1_688

private theorem ec11169_4270_1_781 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec11169_4270_1_195 ec11169_4270_1_688 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec11169_4270_1_195 ec11169_4270_1_688) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_4270_1_195 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 55670000) ec11169_4270_1_195 ec11169_4270_1_688

private theorem ec11169_4270_1_783 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec11169_4270_1_195 ec11169_4270_1_688 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec11169_4270_1_195 ec11169_4270_1_688) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_4270_1_195 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 55670000) ec11169_4270_1_195 ec11169_4270_1_688

private theorem ec11169_4270_1_788 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec11169_4270_1_102 (ec11169_4270_1_715 K ec_h0 ec_h1 sa Q s C sz) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec11169_4270_1_102 (ec11169_4270_1_715 K ec_h0 ec_h1 sa Q s C sz)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_4270_1_102 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_4270_1_175 (ec11169_4270_1_715 K ec_h0 ec_h1 sa Q s C sz)

private theorem ec11169_4270_1_790 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec11169_4270_1_775 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec11169_4270_1_775 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec11169_4270_1_775

private theorem ec11169_4270_1_792 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec11169_4270_1_775 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec11169_4270_1_775 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec11169_4270_1_775 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec11169_4270_1_775

private theorem ec11169_4270_1_793 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec11169_4270_1_102 (ec11169_4270_1_715 K ec_h0 ec_h1 sa Q s C sz) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec11169_4270_1_102 (ec11169_4270_1_715 K ec_h0 ec_h1 sa Q s C sz)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_4270_1_102 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_4270_1_163 (ec11169_4270_1_715 K ec_h0 ec_h1 sa Q s C sz)

private theorem ec11169_4270_1_794 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec11169_4270_1_775 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec11169_4270_1_775 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec11169_4270_1_775

private theorem ec11169_4270_1_795 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec11169_4270_1_775 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec11169_4270_1_775 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec11169_4270_1_775

private theorem ec11169_4270_1_796 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec11169_4270_1_102 (ec11169_4270_1_715 K ec_h0 ec_h1 sa Q s C sz) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec11169_4270_1_102 (ec11169_4270_1_715 K ec_h0 ec_h1 sa Q s C sz) d t :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_4270_1_199 (ec11169_4270_1_715 K ec_h0 ec_h1 sa Q s C sz)

private theorem ec11169_4270_1_797 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec11169_4270_1_102 (ec11169_4270_1_715 K ec_h0 ec_h1 sa Q s C sz) ec11169_4270_1_102 (ec11169_4270_1_715 K ec_h0 ec_h1 sa Q s C sz) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_4270_1_180 (ec11169_4270_1_715 K ec_h0 ec_h1 sa Q s C sz)

private theorem ec11169_4270_1_798 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec11169_4270_1_775 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec11169_4270_1_775 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec11169_4270_1_775 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec11169_4270_1_775

private theorem ec11169_4270_1_800 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec11169_4270_1_115 ec11169_4270_1_719 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec11169_4270_1_115 ec11169_4270_1_719 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1076) ec11169_4270_1_115 ec11169_4270_1_719

private theorem ec11169_4270_1_801 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec11169_4270_1_98 ec11169_4270_1_718 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec11169_4270_1_98 ec11169_4270_1_718 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 503944) ec11169_4270_1_98 ec11169_4270_1_718

private theorem ec11169_4270_1_805 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec11169_4270_1_98 ec11169_4270_1_718 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec11169_4270_1_98 ec11169_4270_1_718) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_4270_1_98 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 503944) ec11169_4270_1_98 ec11169_4270_1_718

private theorem ec11169_4270_1_807 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec11169_4270_1_115 ec11169_4270_1_719 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec11169_4270_1_115 ec11169_4270_1_719) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_4270_1_115 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1076) ec11169_4270_1_115 ec11169_4270_1_719

private theorem ec11169_4270_1_808 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec11169_4270_1_98 ec11169_4270_1_718 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec11169_4270_1_98 ec11169_4270_1_718) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_4270_1_98 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 503944) ec11169_4270_1_98 ec11169_4270_1_718

private theorem ec11169_4270_1_811 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_4270_1_789 K ec_h0 ec_h1 sa Q s C sz) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_4270_1_789 K ec_h0 ec_h1 sa Q s C sz) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec11169_4270_1_789 K ec_h0 ec_h1 sa Q s C sz)

private theorem ec11169_4270_1_813 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec11169_4270_1_98 ec11169_4270_1_718 ec11169_4270_1_98 ec11169_4270_1_718 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 503944) ec11169_4270_1_98 ec11169_4270_1_718

private theorem ec11169_4270_1_815 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec11169_4270_1_115 ec11169_4270_1_719 ec11169_4270_1_115 ec11169_4270_1_719 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1076) ec11169_4270_1_115 ec11169_4270_1_719

private theorem ec11169_4270_1_819 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec11169_4270_1_115 ec11169_4270_1_719 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec11169_4270_1_115 ec11169_4270_1_719) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_4270_1_115 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1076) ec11169_4270_1_115 ec11169_4270_1_719

private theorem ec11169_4270_1_820 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_4270_1_789 K ec_h0 ec_h1 sa Q s C sz) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_4270_1_789 K ec_h0 ec_h1 sa Q s C sz) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec11169_4270_1_789 K ec_h0 ec_h1 sa Q s C sz)

private theorem ec11169_4270_1_821 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec11169_4270_1_818 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec11169_4270_1_818 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec11169_4270_1_818

private theorem ec11169_4270_1_822 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec11169_4270_1_818 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec11169_4270_1_818 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec11169_4270_1_818

private theorem ec11169_4270_1_823 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec11169_4270_1_818 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec11169_4270_1_818 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec11169_4270_1_818

private theorem ec11169_4270_1_824 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec11169_4270_1_804 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec11169_4270_1_804 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec11169_4270_1_804

private theorem ec11169_4270_1_826 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec11169_4270_1_804 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec11169_4270_1_804 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec11169_4270_1_804

private theorem ec11169_4270_1_837 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (d : @OAI.NumberTheory.ExtendedRiemannHypothesis.Digit (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa s), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec11169_4270_1_482 K ec_h0 ec_h1 sa Q s d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec11169_4270_1_300 K ec_h0 ec_h1 sa Q s d))) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (d : @OAI.NumberTheory.ExtendedRiemannHypothesis.Digit (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa s) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec11169_4270_1_482 K ec_h0 ec_h1 sa Q s d) (ec11169_4270_1_300 K ec_h0 ec_h1 sa Q s d) Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec11169_4270_1_86 (ec11169_4270_1_300 K ec_h0 ec_h1 sa Q s d) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one)

private theorem ec11169_4270_1_843 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_4270_1_589 K ec_h0 ec_h1 sa Q s C sz) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_4270_1_589 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4270_1_588 K ec_h0 ec_h1 sa Q s C sz).1

private theorem ec11169_4270_1_846 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec11169_4270_1_775 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec11169_4270_1_86) ec11169_4270_1_289 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec11169_4270_1_775 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec11169_4270_1_86)) (Nat.mul n ec11169_4270_1_289) :=
  ec11169_4270_1_795 ec11169_4270_1_86 ec11169_4270_1_289

private theorem ec11169_4270_1_853 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 605024) ec11169_4270_1_104 (ec11169_4270_1_842 K ec_h0 ec_h1 sa Q s C sz) ec11169_4270_1_104 (ec11169_4270_1_842 K ec_h0 ec_h1 sa Q s C sz) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 605024) ec11169_4270_1_104 (ec11169_4270_1_842 K ec_h0 ec_h1 sa Q s C sz)

private theorem ec11169_4270_1_854 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 605024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 605024) ec11169_4270_1_104 (ec11169_4270_1_842 K ec_h0 ec_h1 sa Q s C sz) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 605024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 605024) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 605024) ec11169_4270_1_104 (ec11169_4270_1_842 K ec_h0 ec_h1 sa Q s C sz) d t :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 605024) ec11169_4270_1_104 (ec11169_4270_1_842 K ec_h0 ec_h1 sa Q s C sz)

private theorem ec11169_4270_1_856 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 605024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 605024) ec11169_4270_1_104 (ec11169_4270_1_842 K ec_h0 ec_h1 sa Q s C sz) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 605024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 605024) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 605024) ec11169_4270_1_104 (ec11169_4270_1_842 K ec_h0 ec_h1 sa Q s C sz)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_4270_1_104 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 605024) ec11169_4270_1_104 (ec11169_4270_1_842 K ec_h0 ec_h1 sa Q s C sz)

private theorem ec11169_4270_1_858 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 605024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 605024) ec11169_4270_1_104 (ec11169_4270_1_842 K ec_h0 ec_h1 sa Q s C sz) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 605024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 605024) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 605024) ec11169_4270_1_104 (ec11169_4270_1_842 K ec_h0 ec_h1 sa Q s C sz)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_4270_1_104 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 605024) ec11169_4270_1_104 (ec11169_4270_1_842 K ec_h0 ec_h1 sa Q s C sz)

private theorem ec11169_4270_1_864 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_4270_1_860 K ec_h0 ec_h1 sa Q s C sz) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_4270_1_860 K ec_h0 ec_h1 sa Q s C sz) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec11169_4270_1_860 K ec_h0 ec_h1 sa Q s C sz)

private theorem ec11169_4270_1_867 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_4270_1_860 K ec_h0 ec_h1 sa Q s C sz) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_4270_1_860 K ec_h0 ec_h1 sa Q s C sz) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec11169_4270_1_860 K ec_h0 ec_h1 sa Q s C sz)

private theorem ec11169_4270_1_868 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_860 K ec_h0 ec_h1 sa Q s C sz) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_860 K ec_h0 ec_h1 sa Q s C sz) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec11169_4270_1_860 K ec_h0 ec_h1 sa Q s C sz)

private theorem ec11169_4270_1_881 :
    ∀ (nw : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 351644) ec11169_4270_1_59 (ec11169_4270_1_471 nw) ec11169_4270_1_22 ec11169_4270_1_271 :=
  fun (nw : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 351644) ec11169_4270_1_59 (ec11169_4270_1_471 nw) ec11169_4270_1_22 (ec11169_4270_1_136 nw) ec11169_4270_1_271 (ec11169_4270_1_561 nw)

private theorem ec11169_4270_1_884 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec11169_4270_1_58 ec11169_4270_1_475 ec11169_4270_1_15 ec11169_4270_1_227 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec11169_4270_1_58 ec11169_4270_1_475 ec11169_4270_1_15 ec11169_4270_1_125 ec11169_4270_1_227 ec11169_4270_1_555

private theorem ec11169_4270_1_969 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 708920) ec11169_4270_1_159 (ec11169_4270_1_910 K ec_h0 ec_h1 sa Q s C sz nw) ec11169_4270_1_159 (ec11169_4270_1_910 K ec_h0 ec_h1 sa Q s C sz nw) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_286 (ec11169_4270_1_910 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_970 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 708920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 708920) ec11169_4270_1_159 (ec11169_4270_1_910 K ec_h0 ec_h1 sa Q s C sz nw) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 708920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 708920) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 708920) ec11169_4270_1_159 (ec11169_4270_1_910 K ec_h0 ec_h1 sa Q s C sz nw) d t :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_278 (ec11169_4270_1_910 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_974 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 708920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 708920) ec11169_4270_1_159 (ec11169_4270_1_910 K ec_h0 ec_h1 sa Q s C sz nw) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 708920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 708920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 708920) ec11169_4270_1_159 (ec11169_4270_1_910 K ec_h0 ec_h1 sa Q s C sz nw)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_4270_1_159 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_281 (ec11169_4270_1_910 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_975 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 708920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 708920) ec11169_4270_1_159 (ec11169_4270_1_910 K ec_h0 ec_h1 sa Q s C sz nw) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 708920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 708920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 708920) ec11169_4270_1_159 (ec11169_4270_1_910 K ec_h0 ec_h1 sa Q s C sz nw)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_4270_1_159 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_228 (ec11169_4270_1_910 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_979 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_4270_1_973 K ec_h0 ec_h1 sa Q s C sz nw) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_4270_1_973 K ec_h0 ec_h1 sa Q s C sz nw) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_973 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.add k l) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec11169_4270_1_973 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_982 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_4270_1_973 K ec_h0 ec_h1 sa Q s C sz nw) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_4270_1_973 K ec_h0 ec_h1 sa Q s C sz nw) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec11169_4270_1_973 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_983 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_4270_1_973 K ec_h0 ec_h1 sa Q s C sz nw) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_4270_1_973 K ec_h0 ec_h1 sa Q s C sz nw) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec11169_4270_1_973 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_984 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_973 K ec_h0 ec_h1 sa Q s C sz nw) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_973 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec11169_4270_1_973 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_986 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_973 K ec_h0 ec_h1 sa Q s C sz nw) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_973 K ec_h0 ec_h1 sa Q s C sz nw) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_973 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.add k l) (Bool.or s_1 t) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec11169_4270_1_973 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1013 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec11169_4270_1_120 ec11169_4270_1_565 ec11169_4270_1_47 ec11169_4270_1_447 :=
  ec11169_4270_1_664 ec11169_4270_1_47 ec11169_4270_1_39 ec11169_4270_1_447 ec11169_4270_1_660

private theorem ec11169_4270_1_1030 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_4270_1_973 K ec_h0 ec_h1 sa Q s C sz nw) ec11169_4270_1_86 ec11169_4270_1_268 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_4270_1_973 K ec_h0 ec_h1 sa Q s C sz nw) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec11169_4270_1_86) (Nat.mul n ec11169_4270_1_268) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_982 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_86 ec11169_4270_1_268

private theorem ec11169_4270_1_1032 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec11169_4270_1_67 ec11169_4270_1_634 ec11169_4270_1_26 ec11169_4270_1_262 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec11169_4270_1_67 ec11169_4270_1_634 ec11169_4270_1_26 ec11169_4270_1_453 ec11169_4270_1_262 ec11169_4270_1_690

private theorem ec11169_4270_1_1034 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec11169_4270_1_102 ec11169_4270_1_637 ec11169_4270_1_60 ec11169_4270_1_442 :=
  ec11169_4270_1_705 ec11169_4270_1_60 ec11169_4270_1_222 ec11169_4270_1_442 ec11169_4270_1_706

private theorem ec11169_4270_1_1043 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (d : @OAI.NumberTheory.ExtendedRiemannHypothesis.Digit (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa s), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_4270_1_237 K ec_h0 ec_h1 sa Q s) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (d : @OAI.NumberTheory.ExtendedRiemannHypothesis.Digit (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa s) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec11169_4270_1_237 K ec_h0 ec_h1 sa Q s) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revEq (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec11169_4270_1_237 K ec_h0 ec_h1 sa Q s) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec11169_4270_1_514 K ec_h0 ec_h1 sa Q s) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec11169_4270_1_454 K ec_h0 ec_h1 sa Q s).2 (ec11169_4270_1_202 K ec_h0 ec_h1 sa Q s).1) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_4270_1_207 K ec_h0 ec_h1 sa Q s d) (ec11169_4270_1_514 K ec_h0 ec_h1 sa Q s) (ec11169_4270_1_183 K ec_h0 ec_h1 sa Q s d) (ec11169_4270_1_192 K ec_h0 ec_h1 sa Q s d)))

private theorem ec11169_4270_1_1044 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec11169_4270_1_102 (ec11169_4270_1_685 K ec_h0 ec_h1 Q) ec11169_4270_1_60 ec11169_4270_1_496 :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec11169_4270_1_746 K ec_h0 ec_h1 Q ec11169_4270_1_60 (ec11169_4270_1_217 K ec_h0 ec_h1 Q) ec11169_4270_1_496 (ec11169_4270_1_753 K ec_h0 ec_h1 Q)

private theorem ec11169_4270_1_1050 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec11169_4270_1_195 ec11169_4270_1_688 ec11169_4270_1_116 ec11169_4270_1_562 :=
  ec11169_4270_1_780 ec11169_4270_1_116 ec11169_4270_1_34 ec11169_4270_1_562 ec11169_4270_1_777

private theorem ec11169_4270_1_1054 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec11169_4270_1_102 (ec11169_4270_1_715 K ec_h0 ec_h1 sa Q s C sz) ec11169_4270_1_60 (ec11169_4270_1_535 K ec_h0 ec_h1 sa Q s C sz) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_4270_1_796 K ec_h0 ec_h1 sa Q s C sz ec11169_4270_1_60 (ec11169_4270_1_217 K ec_h0 ec_h1 Q) (ec11169_4270_1_535 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4270_1_797 K ec_h0 ec_h1 sa Q s C sz)

private theorem ec11169_4270_1_1056 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec11169_4270_1_115 ec11169_4270_1_719 ec11169_4270_1_65 ec11169_4270_1_443 :=
  ec11169_4270_1_800 ec11169_4270_1_65 ec11169_4270_1_453 ec11169_4270_1_443 ec11169_4270_1_815

private theorem ec11169_4270_1_1057 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec11169_4270_1_98 ec11169_4270_1_718 ec11169_4270_1_48 ec11169_4270_1_636 :=
  ec11169_4270_1_801 ec11169_4270_1_48 ec11169_4270_1_39 ec11169_4270_1_636 ec11169_4270_1_813

private theorem ec11169_4270_1_1058 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (d : @OAI.NumberTheory.ExtendedRiemannHypothesis.Digit (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa s), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_4270_1_482 K ec_h0 ec_h1 sa Q s d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (d : @OAI.NumberTheory.ExtendedRiemannHypothesis.Digit (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa s) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_4270_1_300 K ec_h0 ec_h1 sa Q s d) (ec11169_4270_1_482 K ec_h0 ec_h1 sa Q s d) ((ec11169_4270_1_243 K ec_h0 ec_h1 sa Q s d).2.1 (ec11169_4270_1_183 K ec_h0 ec_h1 sa Q s d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec11169_4270_1_482 K ec_h0 ec_h1 sa Q s d) (ec11169_4270_1_300 K ec_h0 ec_h1 sa Q s d) (ec11169_4270_1_837 K ec_h0 ec_h1 sa Q s d))

private theorem ec11169_4270_1_1060 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec11169_4270_1_120 ec11169_4270_1_565 ec11169_4270_1_24 ec11169_4270_1_260 :=
  ec11169_4270_1_664 ec11169_4270_1_24 ec11169_4270_1_34 ec11169_4270_1_260 ec11169_4270_1_1013

private theorem ec11169_4270_1_1072 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec11169_4270_1_102 ec11169_4270_1_637 ec11169_4270_1_18 ec11169_4270_1_282 :=
  ec11169_4270_1_705 ec11169_4270_1_18 ec11169_4270_1_36 ec11169_4270_1_282 ec11169_4270_1_1034

private theorem ec11169_4270_1_1082 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (d : @OAI.NumberTheory.ExtendedRiemannHypothesis.Digit (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa s), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_4270_1_316 K ec_h0 ec_h1 sa Q s) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (d : @OAI.NumberTheory.ExtendedRiemannHypothesis.Digit (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa s) ↦ ec11169_4270_1_219 (ec11169_4270_1_316 K ec_h0 ec_h1 sa Q s) ec11169_4270_1_310 (ec11169_4270_1_149 (ec11169_4270_1_237 K ec_h0 ec_h1 sa Q s) ((ec11169_4270_1_202 K ec_h0 ec_h1 sa Q s).2 (ec11169_4270_1_1043 K ec_h0 ec_h1 sa Q s d)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)

private theorem ec11169_4270_1_1083 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 605024) ec11169_4270_1_104 (ec11169_4270_1_842 K ec_h0 ec_h1 sa Q s C sz) ec11169_4270_1_45 (ec11169_4270_1_542 K ec_h0 ec_h1 sa Q s C sz) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_4270_1_854 K ec_h0 ec_h1 sa Q s C sz ec11169_4270_1_45 (ec11169_4270_1_557 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4270_1_542 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4270_1_853 K ec_h0 ec_h1 sa Q s C sz)

private theorem ec11169_4270_1_1085 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec11169_4270_1_102 (ec11169_4270_1_685 K ec_h0 ec_h1 Q) ec11169_4270_1_18 ec11169_4270_1_282 :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec11169_4270_1_746 K ec_h0 ec_h1 Q ec11169_4270_1_18 ec11169_4270_1_222 ec11169_4270_1_282 (ec11169_4270_1_1044 K ec_h0 ec_h1 Q)

private theorem ec11169_4270_1_1091 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec11169_4270_1_115 ec11169_4270_1_719 ec11169_4270_1_21 ec11169_4270_1_255 :=
  ec11169_4270_1_800 ec11169_4270_1_21 ec11169_4270_1_35 ec11169_4270_1_255 ec11169_4270_1_1056

private theorem ec11169_4270_1_1092 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec11169_4270_1_195 ec11169_4270_1_688 ec11169_4270_1_66 ec11169_4270_1_444 :=
  ec11169_4270_1_780 ec11169_4270_1_66 ec11169_4270_1_35 ec11169_4270_1_444 ec11169_4270_1_1050

private theorem ec11169_4270_1_1094 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec11169_4270_1_102 (ec11169_4270_1_715 K ec_h0 ec_h1 sa Q s C sz) ec11169_4270_1_18 ec11169_4270_1_282 :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_4270_1_796 K ec_h0 ec_h1 sa Q s C sz ec11169_4270_1_18 (ec11169_4270_1_366 K ec_h0 ec_h1 sa Q s C sz) ec11169_4270_1_282 (ec11169_4270_1_1054 K ec_h0 ec_h1 sa Q s C sz)

private theorem ec11169_4270_1_1098 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec11169_4270_1_98 ec11169_4270_1_718 ec11169_4270_1_12 ec11169_4270_1_230 :=
  ec11169_4270_1_801 ec11169_4270_1_12 ec11169_4270_1_453 ec11169_4270_1_230 ec11169_4270_1_1057

private theorem ec11169_4270_1_1109 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 708920) ec11169_4270_1_159 (ec11169_4270_1_910 K ec_h0 ec_h1 sa Q s C sz nw) ec11169_4270_1_99 (ec11169_4270_1_752 nw) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_970 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_99 (ec11169_4270_1_557 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4270_1_752 nw) (ec11169_4270_1_969 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1113 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec11169_4270_1_195 ec11169_4270_1_688 ec11169_4270_1_13 ec11169_4270_1_234 :=
  ec11169_4270_1_780 ec11169_4270_1_13 ec11169_4270_1_36 ec11169_4270_1_234 ec11169_4270_1_1092

private theorem ec11169_4270_1_1116 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 605024) ec11169_4270_1_104 (ec11169_4270_1_842 K ec_h0 ec_h1 sa Q s C sz) ec11169_4270_1_3 ec11169_4270_1_267 :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_4270_1_854 K ec_h0 ec_h1 sa Q s C sz ec11169_4270_1_3 (ec11169_4270_1_366 K ec_h0 ec_h1 sa Q s C sz) ec11169_4270_1_267 (ec11169_4270_1_1083 K ec_h0 ec_h1 sa Q s C sz)

private theorem ec11169_4270_1_1123 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec11169_4270_1_195 ec11169_4270_1_688) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec11169_4270_1_86) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_4270_1_195 (nat_lit 1)) :=
  ec11169_4270_1_783 (nat_lit 1) ec11169_4270_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000)) ec11169_4270_1_1113

private theorem ec11169_4270_1_1150 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 708920) ec11169_4270_1_159 (ec11169_4270_1_910 K ec_h0 ec_h1 sa Q s C sz nw) ec11169_4270_1_53 ec11169_4270_1_627 :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_970 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_53 (ec11169_4270_1_136 nw) ec11169_4270_1_627 (ec11169_4270_1_1109 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1160 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50730772) ec11169_4270_1_552 (ec11169_4270_1_1156 K ec_h0 ec_h1 sa Q s C sz nw) ec11169_4270_1_552 (ec11169_4270_1_1156 K ec_h0 ec_h1 sa Q s C sz nw) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 50730772) ec11169_4270_1_552 (ec11169_4270_1_1156 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1161 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50730772) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50730772) ec11169_4270_1_552 (ec11169_4270_1_1156 K ec_h0 ec_h1 sa Q s C sz nw) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50730772) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50730772) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 50730772) ec11169_4270_1_552 (ec11169_4270_1_1156 K ec_h0 ec_h1 sa Q s C sz nw)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_4270_1_552 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 50730772) ec11169_4270_1_552 (ec11169_4270_1_1156 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1162 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50730772) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50730772) ec11169_4270_1_552 (ec11169_4270_1_1156 K ec_h0 ec_h1 sa Q s C sz nw) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50730772) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50730772) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 50730772) ec11169_4270_1_552 (ec11169_4270_1_1156 K ec_h0 ec_h1 sa Q s C sz nw)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_4270_1_552 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 50730772) ec11169_4270_1_552 (ec11169_4270_1_1156 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1163 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50730772) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50730772) ec11169_4270_1_552 (ec11169_4270_1_1156 K ec_h0 ec_h1 sa Q s C sz nw) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50730772) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50730772) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50730772) ec11169_4270_1_552 (ec11169_4270_1_1156 K ec_h0 ec_h1 sa Q s C sz nw) d t :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 50730772) ec11169_4270_1_552 (ec11169_4270_1_1156 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1164 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1165 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.add k l) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1166 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1167 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.add k l) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1168 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1169 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.add k l) (Bool.or s_1 t) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1170 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.add k l) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1171 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.add k l) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1176 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) ec11169_4270_1_453 ec11169_4270_1_628 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec11169_4270_1_453) (Nat.mul n ec11169_4270_1_628) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1168 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_453 ec11169_4270_1_628

private theorem ec11169_4270_1_1178 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 708920) ec11169_4270_1_159 (ec11169_4270_1_910 K ec_h0 ec_h1 sa Q s C sz nw) ec11169_4270_1_0 ec11169_4270_1_236 :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_970 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_0 ec11169_4270_1_453 ec11169_4270_1_236 (ec11169_4270_1_1150 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1199 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 708920) ec11169_4270_1_159 (ec11169_4270_1_910 K ec_h0 ec_h1 sa Q s C sz nw)) ec11169_4270_1_86 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_4270_1_159 (nat_lit 1)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_974 K ec_h0 ec_h1 sa Q s C sz nw (nat_lit 1) ec11169_4270_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 708920)) (ec11169_4270_1_1178 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1203 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_4270_1_125 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec11169_4270_1_58 ec11169_4270_1_475 (Nat.add ec11169_4270_1_299 ec11169_4270_1_441) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_4270_1_125 (nat_lit 0) (ec11169_4270_1_72 ec11169_4270_1_15) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec11169_4270_1_559) (ec11169_4270_1_549 ec11169_4270_1_15 ec11169_4270_1_125 ec11169_4270_1_227 ec11169_4270_1_555) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec11169_4270_1_559 ec11169_4270_1_299 ec11169_4270_1_441 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec11169_4270_1_559 ec11169_4270_1_173 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec11169_4270_1_559 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_4270_1_86 (nat_lit 0) ec11169_4270_1_103 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec11169_4270_1_559) (ec11169_4270_1_551 (nat_lit 1) ec11169_4270_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec11169_4270_1_884) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec11169_4270_1_559 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec11169_4270_1_86) ec11169_4270_1_125 ec11169_4270_1_190 ec11169_4270_1_157 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec11169_4270_1_559 ec11169_4270_1_86 ec11169_4270_1_114 (nat_lit 1000000) (ec11169_4270_1_549 (nat_lit 1) ec11169_4270_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec11169_4270_1_884)) (ec11169_4270_1_551 ec11169_4270_1_15 ec11169_4270_1_125 ec11169_4270_1_227 ec11169_4270_1_555) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec11169_4270_1_125 ec11169_4270_1_86 Bool.false (nat_lit 1000000) (nat_lit 0) ec11169_4270_1_91)))

private theorem ec11169_4270_1_1204 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_4270_1_156 K ec_h0 ec_h1 Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_4270_1_125 (ec11169_4270_1_156 K ec_h0 ec_h1 Q) ec11169_4270_1_1203 (ec11169_4270_1_445 K ec_h0 ec_h1 sa Q s C sz)

private theorem ec11169_4270_1_1205 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec11169_4270_1_125) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_4270_1_156 K ec_h0 ec_h1 Q)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec11169_4270_1_125 (ec11169_4270_1_156 K ec_h0 ec_h1 Q) (ec11169_4270_1_445 K ec_h0 ec_h1 sa Q s C sz) ec11169_4270_1_1203

private theorem ec11169_4270_1_1207 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_4270_1_156 K ec_h0 ec_h1 Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_4270_1_304 K ec_h0 ec_h1 sa Q s C sz)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec11169_4270_1_156 K ec_h0 ec_h1 Q) (ec11169_4270_1_304 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4270_1_477 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4270_1_1204 K ec_h0 ec_h1 sa Q s C sz)

private theorem ec11169_4270_1_1208 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_4270_1_304 K ec_h0 ec_h1 sa Q s C sz) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_4270_1_156 K ec_h0 ec_h1 Q) (ec11169_4270_1_304 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4270_1_1204 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4270_1_477 K ec_h0 ec_h1 sa Q s C sz)

private theorem ec11169_4270_1_1211 :
    @LT.lt Real Real.instLT ec11169_4270_1_458 ec11169_4270_1_155 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec11169_4270_1_67 ec11169_4270_1_634 (Nat.add ec11169_4270_1_290 ec11169_4270_1_166) ec11169_4270_1_458 ec11169_4270_1_155 (Nat.mul (nat_lit 10) ec11169_4270_1_188) (Nat.mul (nat_lit 7) ec11169_4270_1_106) (ec11169_4270_1_699 ec11169_4270_1_453 ec11169_4270_1_188 (nat_lit 10) (ec11169_4270_1_687 ec11169_4270_1_26 ec11169_4270_1_453 ec11169_4270_1_262 ec11169_4270_1_690)) (ec11169_4270_1_698 ec11169_4270_1_86 ec11169_4270_1_106 (nat_lit 7) (ec11169_4270_1_689 (nat_lit 1) ec11169_4270_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec11169_4270_1_1032)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec11169_4270_1_692 ec11169_4270_1_463 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec11169_4270_1_86) ec11169_4270_1_290 ec11169_4270_1_166 (ec11169_4270_1_698 ec11169_4270_1_453 ec11169_4270_1_165 (nat_lit 100) (ec11169_4270_1_689 ec11169_4270_1_26 ec11169_4270_1_453 ec11169_4270_1_262 ec11169_4270_1_690)) (ec11169_4270_1_699 ec11169_4270_1_86 ec11169_4270_1_109 (nat_lit 70) (ec11169_4270_1_687 (nat_lit 1) ec11169_4270_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec11169_4270_1_1032)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)

private theorem ec11169_4270_1_1213 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_4270_1_414 K ec_h0 ec_h1 sa Q s C sz) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_4270_1_366 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4270_1_414 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4270_1_219 (ec11169_4270_1_366 K ec_h0 ec_h1 sa Q s C sz) ec11169_4270_1_310 (ec11169_4270_1_149 (ec11169_4270_1_304 K ec_h0 ec_h1 sa Q s C sz) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec11169_4270_1_168 K ec_h0 ec_h1 sa Q s C sz)).2 (ec11169_4270_1_1208 K ec_h0 ec_h1 sa Q s C sz)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec11169_4270_1_414 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4270_1_366 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4270_1_678 K ec_h0 ec_h1 sa Q s C sz))

private theorem ec11169_4270_1_1214 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50730772) ec11169_4270_1_552 (ec11169_4270_1_1156 K ec_h0 ec_h1 sa Q s C sz nw) ec11169_4270_1_523 (ec11169_4270_1_1144 K ec_h0 ec_h1 sa Q s C sz nw) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1163 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_523 (ec11169_4270_1_495 K ec_h0 ec_h1 sa Q s C) (ec11169_4270_1_1144 K ec_h0 ec_h1 sa Q s C sz nw) (ec11169_4270_1_1160 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1217 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50730772) ec11169_4270_1_552 (ec11169_4270_1_1156 K ec_h0 ec_h1 sa Q s C sz nw) ec11169_4270_1_503 (ec11169_4270_1_1124 K ec_h0 ec_h1 sa Q s C sz) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1163 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_503 (ec11169_4270_1_136 nw) (ec11169_4270_1_1124 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4270_1_1214 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1221 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50730772) ec11169_4270_1_552 (ec11169_4270_1_1156 K ec_h0 ec_h1 sa Q s C sz nw) ec11169_4270_1_481 (ec11169_4270_1_1118 K ec_h0 ec_h1 sa Q s C sz) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1163 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_481 (ec11169_4270_1_414 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4270_1_1118 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4270_1_1217 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1223 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50730772) ec11169_4270_1_552 (ec11169_4270_1_1156 K ec_h0 ec_h1 sa Q s C sz nw) ec11169_4270_1_461 (ec11169_4270_1_1107 K ec_h0 ec_h1 sa Q s C sz) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1163 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_461 (ec11169_4270_1_520 K ec_h0 ec_h1 sa Q s C) (ec11169_4270_1_1107 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4270_1_1221 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1227 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50730772) ec11169_4270_1_552 (ec11169_4270_1_1156 K ec_h0 ec_h1 sa Q s C sz nw) ec11169_4270_1_448 (ec11169_4270_1_1099 K ec_h0 ec_h1 sa Q s C sz) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1163 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_448 ec11169_4270_1_39 (ec11169_4270_1_1099 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4270_1_1223 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1230 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50730772) ec11169_4270_1_552 (ec11169_4270_1_1156 K ec_h0 ec_h1 sa Q s C sz nw) ec11169_4270_1_437 (ec11169_4270_1_1088 K ec_h0 ec_h1 sa Q s C sz) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1163 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_437 ec11169_4270_1_34 (ec11169_4270_1_1088 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4270_1_1227 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1235 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50730772) ec11169_4270_1_552 (ec11169_4270_1_1156 K ec_h0 ec_h1 sa Q s C sz nw) ec11169_4270_1_407 (ec11169_4270_1_1081 K ec_h0 ec_h1 sa Q s C sz) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1163 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_407 ec11169_4270_1_35 (ec11169_4270_1_1081 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4270_1_1230 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1239 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50730772) ec11169_4270_1_552 (ec11169_4270_1_1156 K ec_h0 ec_h1 sa Q s C sz nw) ec11169_4270_1_397 (ec11169_4270_1_1071 K ec_h0 ec_h1 sa Q s C sz) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1163 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_397 ec11169_4270_1_36 (ec11169_4270_1_1071 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4270_1_1235 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1242 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50730772) ec11169_4270_1_552 (ec11169_4270_1_1156 K ec_h0 ec_h1 sa Q s C sz nw) ec11169_4270_1_361 (ec11169_4270_1_1055 K ec_h0 ec_h1 sa Q s C sz) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1163 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_361 (ec11169_4270_1_217 K ec_h0 ec_h1 Q) (ec11169_4270_1_1055 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4270_1_1239 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1243 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50730772) ec11169_4270_1_552 (ec11169_4270_1_1156 K ec_h0 ec_h1 sa Q s C sz nw) ec11169_4270_1_254 (ec11169_4270_1_1037 K ec_h0 ec_h1 sa Q s C sz) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1163 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_254 ec11169_4270_1_222 (ec11169_4270_1_1037 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4270_1_1242 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1246 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50730772) ec11169_4270_1_552 (ec11169_4270_1_1156 K ec_h0 ec_h1 sa Q s C sz nw) ec11169_4270_1_174 (ec11169_4270_1_934 K ec_h0 ec_h1 sa Q s C sz) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1163 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_174 (ec11169_4270_1_557 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4270_1_934 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4270_1_1243 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1249 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50730772) ec11169_4270_1_552 (ec11169_4270_1_1156 K ec_h0 ec_h1 sa Q s C sz nw) ec11169_4270_1_118 (ec11169_4270_1_825 K ec_h0 ec_h1 sa Q s C sz) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1163 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_118 (ec11169_4270_1_518 K ec_h0 ec_h1 sa Q s C) (ec11169_4270_1_825 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4270_1_1246 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1250 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec11169_4270_1_775 (Nat.add ec11169_4270_1_602 ec11169_4270_1_901) (Bool.or Bool.true Bool.true) :=
  ec11169_4270_1_798 ec11169_4270_1_602 ec11169_4270_1_901 Bool.true Bool.true (ec11169_4270_1_790 ec11169_4270_1_563 Bool.true (nat_lit 38399) (ec11169_4270_1_792 ec11169_4270_1_143 ec11169_4270_1_77 ec11169_4270_1_346 ec11169_4270_1_411 (ec11169_4270_1_846 (nat_lit 69) ec11169_4270_1_1123) (ec11169_4270_1_794 ec11169_4270_1_35 ec11169_4270_1_383 (nat_lit 100) (ec11169_4270_1_781 ec11169_4270_1_66 ec11169_4270_1_35 ec11169_4270_1_444 ec11169_4270_1_1050)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1076) ec11169_4270_1_115 ec11169_4270_1_719 (Nat.add ec11169_4270_1_507 ec11169_4270_1_513) ec11169_4270_1_143 ec11169_4270_1_77 (Nat.mul (nat_lit 69) ec11169_4270_1_189) (Nat.mul (nat_lit 100) ec11169_4270_1_269) (ec11169_4270_1_826 ec11169_4270_1_86 ec11169_4270_1_189 (nat_lit 69) (ec11169_4270_1_819 (nat_lit 1) ec11169_4270_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec11169_4270_1_1091)) (ec11169_4270_1_824 ec11169_4270_1_35 ec11169_4270_1_269 (nat_lit 100) (ec11169_4270_1_807 ec11169_4270_1_21 ec11169_4270_1_35 ec11169_4270_1_255 ec11169_4270_1_1056)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec11169_4270_1_804 ec11169_4270_1_507 ec11169_4270_1_513 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec11169_4270_1_804 ec11169_4270_1_143 ec11169_4270_1_463 ec11169_4270_1_280 ec11169_4270_1_386 (ec11169_4270_1_824 ec11169_4270_1_86 ec11169_4270_1_182 (nat_lit 69) (ec11169_4270_1_807 (nat_lit 1) ec11169_4270_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec11169_4270_1_1091)) (ec11169_4270_1_826 ec11169_4270_1_453 ec11169_4270_1_353 (nat_lit 100) (ec11169_4270_1_819 ec11169_4270_1_65 ec11169_4270_1_453 ec11169_4270_1_443 ec11169_4270_1_815)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec11169_4270_1_804 ec11169_4270_1_487 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec11169_4270_1_804 ec11169_4270_1_453 ec11169_4270_1_35 ec11169_4270_1_330 ec11169_4270_1_265 (ec11169_4270_1_807 ec11169_4270_1_65 ec11169_4270_1_453 ec11169_4270_1_443 ec11169_4270_1_815) (ec11169_4270_1_819 ec11169_4270_1_21 ec11169_4270_1_35 ec11169_4270_1_255 ec11169_4270_1_1056) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))))))) (ec11169_4270_1_798 ec11169_4270_1_623 ec11169_4270_1_747 Bool.true Bool.false (ec11169_4270_1_790 ec11169_4270_1_584 Bool.true (nat_lit 99) (ec11169_4270_1_792 ec11169_4270_1_152 ec11169_4270_1_92 ec11169_4270_1_356 ec11169_4270_1_440 (ec11169_4270_1_846 (nat_lit 61479) ec11169_4270_1_1123) (ec11169_4270_1_794 ec11169_4270_1_34 ec11169_4270_1_418 (nat_lit 6400) (ec11169_4270_1_781 ec11169_4270_1_116 ec11169_4270_1_34 ec11169_4270_1_562 ec11169_4270_1_777)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 850232) ec11169_4270_1_120 ec11169_4270_1_565 (Nat.add ec11169_4270_1_539 ec11169_4270_1_543) ec11169_4270_1_152 ec11169_4270_1_92 (Nat.mul (nat_lit 61479) ec11169_4270_1_191) (Nat.mul (nat_lit 6400) ec11169_4270_1_229) (ec11169_4270_1_668 ec11169_4270_1_86 ec11169_4270_1_191 (nat_lit 61479) (ec11169_4270_1_662 (nat_lit 1) ec11169_4270_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 850232)) ec11169_4270_1_1060)) (ec11169_4270_1_675 ec11169_4270_1_34 ec11169_4270_1_229 (nat_lit 6400) (ec11169_4270_1_665 ec11169_4270_1_24 ec11169_4270_1_34 ec11169_4270_1_260 ec11169_4270_1_1013)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec11169_4270_1_663 ec11169_4270_1_539 ec11169_4270_1_543 Bool.true Bool.false (ec11169_4270_1_673 ec11169_4270_1_498 Bool.true (nat_lit 5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec11169_4270_1_663 ec11169_4270_1_130 ec11169_4270_1_87 ec11169_4270_1_261 ec11169_4270_1_381 (ec11169_4270_1_675 ec11169_4270_1_86 ec11169_4270_1_194 (nat_lit 20493) (ec11169_4270_1_665 (nat_lit 1) ec11169_4270_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 850232)) ec11169_4270_1_1060)) (ec11169_4270_1_668 ec11169_4270_1_39 ec11169_4270_1_329 (nat_lit 12800) (ec11169_4270_1_662 ec11169_4270_1_47 ec11169_4270_1_39 ec11169_4270_1_447 ec11169_4270_1_660)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 503944) ec11169_4270_1_98 ec11169_4270_1_718 (Nat.add ec11169_4270_1_515 ec11169_4270_1_574) ec11169_4270_1_130 ec11169_4270_1_87 (Nat.mul (nat_lit 20493) ec11169_4270_1_187) (Nat.mul (nat_lit 12800) ec11169_4270_1_357) (ec11169_4270_1_822 ec11169_4270_1_86 ec11169_4270_1_187 (nat_lit 20493) (ec11169_4270_1_808 (nat_lit 1) ec11169_4270_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec11169_4270_1_1098)) (ec11169_4270_1_821 ec11169_4270_1_39 ec11169_4270_1_357 (nat_lit 12800) (ec11169_4270_1_805 ec11169_4270_1_48 ec11169_4270_1_39 ec11169_4270_1_636 ec11169_4270_1_813)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec11169_4270_1_818 ec11169_4270_1_515 ec11169_4270_1_574 Bool.true Bool.false (ec11169_4270_1_823 ec11169_4270_1_489 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec11169_4270_1_818 ec11169_4270_1_143 ec11169_4270_1_463 ec11169_4270_1_287 ec11169_4270_1_325 (ec11169_4270_1_821 ec11169_4270_1_86 ec11169_4270_1_206 (nat_lit 69) (ec11169_4270_1_805 (nat_lit 1) ec11169_4270_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec11169_4270_1_1098)) (ec11169_4270_1_822 ec11169_4270_1_453 ec11169_4270_1_285 (nat_lit 100) (ec11169_4270_1_808 ec11169_4270_1_12 ec11169_4270_1_453 ec11169_4270_1_230 ec11169_4270_1_1057)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec11169_4270_1_823 ec11169_4270_1_529 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec11169_4270_1_818 ec11169_4270_1_464 ec11169_4270_1_78 ec11169_4270_1_335 ec11169_4270_1_389 (ec11169_4270_1_821 ec11169_4270_1_453 ec11169_4270_1_270 (nat_lit 594) (ec11169_4270_1_805 ec11169_4270_1_12 ec11169_4270_1_453 ec11169_4270_1_230 ec11169_4270_1_1057)) (ec11169_4270_1_822 ec11169_4270_1_39 ec11169_4270_1_345 (nat_lit 256) (ec11169_4270_1_808 ec11169_4270_1_48 ec11169_4270_1_39 ec11169_4270_1_636 ec11169_4270_1_813)) ec11169_4270_1_312)))))) (ec11169_4270_1_673 ec11169_4270_1_506 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec11169_4270_1_663 ec11169_4270_1_84 ec11169_4270_1_34 ec11169_4270_1_376 ec11169_4270_1_246 (ec11169_4270_1_675 ec11169_4270_1_39 ec11169_4270_1_344 (nat_lit 6) (ec11169_4270_1_665 ec11169_4270_1_47 ec11169_4270_1_39 ec11169_4270_1_447 ec11169_4270_1_660)) (ec11169_4270_1_662 ec11169_4270_1_24 ec11169_4270_1_34 ec11169_4270_1_260 ec11169_4270_1_1013) ec11169_4270_1_146)))))) (ec11169_4270_1_790 ec11169_4270_1_726 Bool.false (nat_lit 639999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec11169_4270_1_775 ec11169_4270_1_235 ec11169_4270_1_36 ec11169_4270_1_611 ec11169_4270_1_343 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec11169_4270_1_775 ec11169_4270_1_79 ec11169_4270_1_34 ec11169_4270_1_421 ec11169_4270_1_422 (ec11169_4270_1_795 ec11169_4270_1_35 ec11169_4270_1_396 (nat_lit 6) (ec11169_4270_1_783 ec11169_4270_1_66 ec11169_4270_1_35 ec11169_4270_1_444 ec11169_4270_1_1050)) (ec11169_4270_1_783 ec11169_4270_1_116 ec11169_4270_1_34 ec11169_4270_1_562 ec11169_4270_1_777)) (ec11169_4270_1_781 ec11169_4270_1_13 ec11169_4270_1_36 ec11169_4270_1_234 ec11169_4270_1_1092) ec11169_4270_1_308)))

private theorem ec11169_4270_1_1253 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 50730772) ec11169_4270_1_552 (ec11169_4270_1_1156 K ec_h0 ec_h1 sa Q s C sz nw)) ec11169_4270_1_453 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_4270_1_552 ec11169_4270_1_56) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1161 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_56 ec11169_4270_1_453 (ec11169_4270_1_537 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4270_1_1249 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1254 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50730772) ec11169_4270_1_552 (ec11169_4270_1_1156 K ec_h0 ec_h1 sa Q s C sz nw) ec11169_4270_1_56 (ec11169_4270_1_537 K ec_h0 ec_h1 sa Q s C sz) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1163 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_56 ec11169_4270_1_453 (ec11169_4270_1_537 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4270_1_1249 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1255 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 50730772) ec11169_4270_1_552 (ec11169_4270_1_1156 K ec_h0 ec_h1 sa Q s C sz nw)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec11169_4270_1_453) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_4270_1_552 ec11169_4270_1_56) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1162 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_56 ec11169_4270_1_453 (ec11169_4270_1_537 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4270_1_1249 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1260 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (ec11169_4270_1_495 K ec_h0 ec_h1 sa Q s C) ec11169_4270_1_834 → @Eq Real (ec11169_4270_1_518 K ec_h0 ec_h1 sa Q s C) (ec11169_4270_1_495 K ec_h0 ec_h1 sa Q s C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.add ec11169_4270_1_654 ec11169_4270_1_834) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1167 K ec_h0 ec_h1 sa Q s C sz nw (ec11169_4270_1_518 K ec_h0 ec_h1 sa Q s C) (ec11169_4270_1_495 K ec_h0 ec_h1 sa Q s C) ec11169_4270_1_654 ec11169_4270_1_834 (ec11169_4270_1_1162 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_118 (ec11169_4270_1_518 K ec_h0 ec_h1 sa Q s C) (ec11169_4270_1_825 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4270_1_1246 K ec_h0 ec_h1 sa Q s C sz nw))

private theorem ec11169_4270_1_1261 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (d : @OAI.NumberTheory.ExtendedRiemannHypothesis.Digit (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa s) (nw : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.mul (Nat.succ (nat_lit 6399)) ec11169_4270_1_1022) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (d : @OAI.NumberTheory.ExtendedRiemannHypothesis.Digit (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa s) (nw : Nat) ↦ ec11169_4270_1_1164 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_1022 Bool.false (nat_lit 6399) (ec11169_4270_1_1170 K ec_h0 ec_h1 sa Q s C sz nw (ec11169_4270_1_520 K ec_h0 ec_h1 sa Q s C) (ec11169_4270_1_414 K ec_h0 ec_h1 sa Q s C sz) ec11169_4270_1_776 ec11169_4270_1_817 (ec11169_4270_1_1162 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_461 (ec11169_4270_1_520 K ec_h0 ec_h1 sa Q s C) (ec11169_4270_1_1107 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4270_1_1221 K ec_h0 ec_h1 sa Q s C sz nw)) (ec11169_4270_1_1161 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_481 (ec11169_4270_1_414 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4270_1_1118 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4270_1_1217 K ec_h0 ec_h1 sa Q s C sz nw)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_le Bool.false (ec11169_4270_1_494 K ec_h0 ec_h1 sa Q s C) (ec11169_4270_1_375 K ec_h0 ec_h1 sa Q s C sz) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec11169_4270_1_472 K ec_h0 ec_h1 sa Q s C) (ec11169_4270_1_364 K ec_h0 ec_h1 sa Q s C sz) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.poly_le K ec_h0 ec_h1 sa Q s C sz) ((ec11169_4270_1_369 K ec_h0 ec_h1 sa Q s C).1 (ec11169_4270_1_1043 K ec_h0 ec_h1 sa Q s d))) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_4270_1_474 K ec_h0 ec_h1 sa Q s C) (ec11169_4270_1_494 K ec_h0 ec_h1 sa Q s C) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec11169_4270_1_41 C) (ec11169_4270_1_316 K ec_h0 ec_h1 sa Q s)).2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules C).1 (ec11169_4270_1_1082 K ec_h0 ec_h1 sa Q s d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec11169_4270_1_494 K ec_h0 ec_h1 sa Q s C) (ec11169_4270_1_474 K ec_h0 ec_h1 sa Q s C) (ec11169_4270_1_399 K ec_h0 ec_h1 sa Q s C))) (ec11169_4270_1_1213 K ec_h0 ec_h1 sa Q s C sz)))

private theorem ec11169_4270_1_1267 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 50730772) ec11169_4270_1_552 (ec11169_4270_1_1156 K ec_h0 ec_h1 sa Q s C sz nw)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec11169_4270_1_366 K ec_h0 ec_h1 sa Q s C sz)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_4270_1_552 ec11169_4270_1_9) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1162 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_9 (ec11169_4270_1_366 K ec_h0 ec_h1 sa Q s C sz) ec11169_4270_1_272 (ec11169_4270_1_1254 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1268 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50730772) ec11169_4270_1_552 (ec11169_4270_1_1156 K ec_h0 ec_h1 sa Q s C sz nw) ec11169_4270_1_9 ec11169_4270_1_272 :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1163 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_9 (ec11169_4270_1_366 K ec_h0 ec_h1 sa Q s C sz) ec11169_4270_1_272 (ec11169_4270_1_1254 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1269 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 50730772) ec11169_4270_1_552 (ec11169_4270_1_1156 K ec_h0 ec_h1 sa Q s C sz nw)) (ec11169_4270_1_366 K ec_h0 ec_h1 sa Q s C sz) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_4270_1_552 ec11169_4270_1_9) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1161 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_9 (ec11169_4270_1_366 K ec_h0 ec_h1 sa Q s C sz) ec11169_4270_1_272 (ec11169_4270_1_1254 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1270 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec11169_4270_1_453)) (Nat.mul (nat_lit 594) ec11169_4270_1_640) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1166 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_453 ec11169_4270_1_640 (nat_lit 594) (ec11169_4270_1_1255 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1271 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec11169_4270_1_453) (Nat.mul (nat_lit 2) ec11169_4270_1_628) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1176 K ec_h0 ec_h1 sa Q s C sz nw (nat_lit 2) (ec11169_4270_1_1253 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1272 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec11169_4270_1_453) (Nat.mul (nat_lit 100) ec11169_4270_1_628) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1176 K ec_h0 ec_h1 sa Q s C sz nw (nat_lit 100) (ec11169_4270_1_1253 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1273 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) ec11169_4270_1_35 ec11169_4270_1_728 → @Eq Real ec11169_4270_1_35 ec11169_4270_1_453 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.add ec11169_4270_1_640 ec11169_4270_1_728) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1171 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_453 ec11169_4270_1_35 ec11169_4270_1_640 ec11169_4270_1_728 (ec11169_4270_1_1255 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1280 :
    @LT.lt Real Real.instLT ec11169_4270_1_129 ec11169_4270_1_88 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 55670000) ec11169_4270_1_195 ec11169_4270_1_688 (Nat.add ec11169_4270_1_602 ec11169_4270_1_901) ec11169_4270_1_129 ec11169_4270_1_88 (Nat.mul (nat_lit 3519) ec11169_4270_1_244) (Nat.mul (nat_lit 256) ec11169_4270_1_342) (ec11169_4270_1_794 ec11169_4270_1_86 ec11169_4270_1_244 (nat_lit 3519) (ec11169_4270_1_781 (nat_lit 1) ec11169_4270_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000)) ec11169_4270_1_1113)) (ec11169_4270_1_795 ec11169_4270_1_36 ec11169_4270_1_342 (nat_lit 256) (ec11169_4270_1_783 ec11169_4270_1_13 ec11169_4270_1_36 ec11169_4270_1_234 ec11169_4270_1_1092)) (nat_lit 2499) ((by decide +kernel)) ec11169_4270_1_1250

private theorem ec11169_4270_1_1284 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 50730772) ec11169_4270_1_552 (ec11169_4270_1_1156 K ec_h0 ec_h1 sa Q s C sz nw)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec11169_4270_1_86) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_4270_1_552 (nat_lit 1)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1162 K ec_h0 ec_h1 sa Q s C sz nw (nat_lit 1) ec11169_4270_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 50730772)) (ec11169_4270_1_1268 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1285 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 50730772) ec11169_4270_1_552 (ec11169_4270_1_1156 K ec_h0 ec_h1 sa Q s C sz nw)) ec11169_4270_1_86 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_4270_1_552 (nat_lit 1)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1161 K ec_h0 ec_h1 sa Q s C sz nw (nat_lit 1) ec11169_4270_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 50730772)) (ec11169_4270_1_1268 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1286 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 40) (ec11169_4270_1_366 K ec_h0 ec_h1 sa Q s C sz))) (Nat.mul (nat_lit 40) ec11169_4270_1_620) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1166 K ec_h0 ec_h1 sa Q s C sz nw (ec11169_4270_1_366 K ec_h0 ec_h1 sa Q s C sz) ec11169_4270_1_620 (nat_lit 40) (ec11169_4270_1_1267 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1289 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) ec11169_4270_1_78 ec11169_4270_1_774 → @LE.le Real Real.instLE ec11169_4270_1_464 ec11169_4270_1_78 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.add ec11169_4270_1_658 ec11169_4270_1_774) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1170 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_464 ec11169_4270_1_78 ec11169_4270_1_658 ec11169_4270_1_774 (ec11169_4270_1_1270 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1292 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec11169_4270_1_707 (Nat.add ec11169_4270_1_253 ec11169_4270_1_323) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec11169_4270_1_707 ec11169_4270_1_129 ec11169_4270_1_88 ec11169_4270_1_253 ec11169_4270_1_323 (ec11169_4270_1_712 ec11169_4270_1_86 ec11169_4270_1_172 (nat_lit 3519) (ec11169_4270_1_704 (nat_lit 1) ec11169_4270_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) ec11169_4270_1_1072)) (ec11169_4270_1_709 ec11169_4270_1_36 ec11169_4270_1_288 (nat_lit 256) (ec11169_4270_1_703 ec11169_4270_1_18 ec11169_4270_1_36 ec11169_4270_1_282 ec11169_4270_1_1034)) ec11169_4270_1_1280

private theorem ec11169_4270_1_1293 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), @Eq Real ec11169_4270_1_34 ec11169_4270_1_84 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.add ec11169_4270_1_778 ec11169_4270_1_741) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1171 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_84 ec11169_4270_1_34 ec11169_4270_1_778 ec11169_4270_1_741 (ec11169_4270_1_1166 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_39 ec11169_4270_1_758 (nat_lit 6) (ec11169_4270_1_1162 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_448 ec11169_4270_1_39 (ec11169_4270_1_1099 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4270_1_1223 K ec_h0 ec_h1 sa Q s C sz nw))) (ec11169_4270_1_1161 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_437 ec11169_4270_1_34 (ec11169_4270_1_1088 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4270_1_1227 K ec_h0 ec_h1 sa Q s C sz nw))

private theorem ec11169_4270_1_1294 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.add ec11169_4270_1_778 ec11169_4270_1_741) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1293 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_146

private theorem ec11169_4270_1_1295 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec11169_4270_1_707 ec11169_4270_1_511 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec11169_4270_1_707 (Nat.add ec11169_4270_1_484 ec11169_4270_1_511) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec11169_4270_1_707 ec11169_4270_1_484 ec11169_4270_1_511 Bool.true Bool.false ec11169_4270_1_1292

private theorem ec11169_4270_1_1296 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), @Eq Real (ec11169_4270_1_518 K ec_h0 ec_h1 sa Q s C) (ec11169_4270_1_495 K ec_h0 ec_h1 sa Q s C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.add ec11169_4270_1_654 ec11169_4270_1_834) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1260 K ec_h0 ec_h1 sa Q s C sz nw (ec11169_4270_1_1161 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_523 (ec11169_4270_1_495 K ec_h0 ec_h1 sa Q s C) (ec11169_4270_1_1144 K ec_h0 ec_h1 sa Q s C sz nw) (ec11169_4270_1_1160 K ec_h0 ec_h1 sa Q s C sz nw))

private theorem ec11169_4270_1_1300 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec11169_4270_1_86)) (Nat.mul (nat_lit 69) ec11169_4270_1_591) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1166 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_86 ec11169_4270_1_591 (nat_lit 69) (ec11169_4270_1_1284 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1303 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (ec11169_4270_1_557 K ec_h0 ec_h1 sa Q s C sz) ec11169_4270_1_670 → @Eq Real (ec11169_4270_1_557 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4270_1_400 K ec_h0 ec_h1 sa Q s C sz) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.add ec11169_4270_1_638 ec11169_4270_1_670) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1171 K ec_h0 ec_h1 sa Q s C sz nw (ec11169_4270_1_400 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4270_1_557 K ec_h0 ec_h1 sa Q s C sz) ec11169_4270_1_638 ec11169_4270_1_670 (ec11169_4270_1_1286 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1304 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.add ec11169_4270_1_654 ec11169_4270_1_834) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1296 K ec_h0 ec_h1 sa Q s C sz nw (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec11169_4270_1_497 K ec_h0 ec_h1 sa Q s C) (ec11169_4270_1_474 K ec_h0 ec_h1 sa Q s C) (OAI.NumberTheory.Transcendence.Arith.Scl.eqComp (ec11169_4270_1_497 K ec_h0 ec_h1 sa Q s C) (ec11169_4270_1_494 K ec_h0 ec_h1 sa Q s C) (ec11169_4270_1_474 K ec_h0 ec_h1 sa Q s C) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec11169_4270_1_470 K ec_h0 ec_h1 sa Q s C) (ec11169_4270_1_472 K ec_h0 ec_h1 sa Q s C) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (ec11169_4270_1_141 K ec_h0 ec_h1 sa Q s) C)) (ec11169_4270_1_399 K ec_h0 ec_h1 sa Q s C)))

private theorem ec11169_4270_1_1305 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec11169_4270_1_707 (Nat.add ec11169_4270_1_484 ec11169_4270_1_511) (Bool.or Bool.true Bool.false) :=
  ec11169_4270_1_1295 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec11169_4270_1_707 ec11169_4270_1_491 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec11169_4270_1_707 ec11169_4270_1_36 ec11169_4270_1_222 ec11169_4270_1_250 ec11169_4270_1_326 (ec11169_4270_1_704 ec11169_4270_1_18 ec11169_4270_1_36 ec11169_4270_1_282 ec11169_4270_1_1034) (ec11169_4270_1_703 ec11169_4270_1_60 ec11169_4270_1_222 ec11169_4270_1_442 ec11169_4270_1_706) ec11169_4270_1_433))

private theorem ec11169_4270_1_1306 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_4270_1_86 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.add (nat_lit 0) ec11169_4270_1_595) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1165 K ec_h0 ec_h1 sa Q s C sz nw OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_4270_1_86 (nat_lit 0) ec11169_4270_1_595 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw)) (ec11169_4270_1_1285 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1307 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.add (nat_lit 0) ec11169_4270_1_595) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1306 K ec_h0 ec_h1 sa Q s C sz nw OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec11169_4270_1_1308 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.mul (Nat.succ (nat_lit 249599)) ec11169_4270_1_1002) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1164 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_1002 Bool.false (nat_lit 249599) (ec11169_4270_1_1294 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1310 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) ec11169_4270_1_463 ec11169_4270_1_659 → @LT.lt Real Real.instLT ec11169_4270_1_143 ec11169_4270_1_463 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.add ec11169_4270_1_606 ec11169_4270_1_659) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1165 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_143 ec11169_4270_1_463 ec11169_4270_1_606 ec11169_4270_1_659 (ec11169_4270_1_1300 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1316 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.mul (Nat.succ (nat_lit 6399)) ec11169_4270_1_967) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1164 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_967 Bool.false (nat_lit 6399) (ec11169_4270_1_1304 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1317 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), @LE.le Real Real.instLE (ec11169_4270_1_136 nw) (ec11169_4270_1_518 K ec_h0 ec_h1 sa Q s C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.add ec11169_4270_1_829 ec11169_4270_1_649) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1170 K ec_h0 ec_h1 sa Q s C sz nw (ec11169_4270_1_136 nw) (ec11169_4270_1_518 K ec_h0 ec_h1 sa Q s C) ec11169_4270_1_829 ec11169_4270_1_649 (ec11169_4270_1_1162 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_503 (ec11169_4270_1_136 nw) (ec11169_4270_1_1124 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4270_1_1214 K ec_h0 ec_h1 sa Q s C sz nw)) (ec11169_4270_1_1161 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_118 (ec11169_4270_1_518 K ec_h0 ec_h1 sa Q s C) (ec11169_4270_1_825 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4270_1_1246 K ec_h0 ec_h1 sa Q s C sz nw))

private theorem ec11169_4270_1_1319 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.mul (Nat.succ (nat_lit 3422192)) ec11169_4270_1_614) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1164 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_614 Bool.true (nat_lit 3422192) (ec11169_4270_1_1307 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1321 :
    @LT.lt Real Real.instLT ec11169_4270_1_129 ec11169_4270_1_307 :=
  ec11169_4270_1_171 ec11169_4270_1_637 ec11169_4270_1_772 ec11169_4270_1_129 ec11169_4270_1_307 ec11169_4270_1_277 ec11169_4270_1_371 (ec11169_4270_1_709 ec11169_4270_1_86 ec11169_4270_1_196 (nat_lit 3519) (ec11169_4270_1_703 (nat_lit 1) ec11169_4270_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) ec11169_4270_1_1072)) (ec11169_4270_1_712 ec11169_4270_1_222 ec11169_4270_1_317 (nat_lit 256) (ec11169_4270_1_704 ec11169_4270_1_60 ec11169_4270_1_222 ec11169_4270_1_442 ec11169_4270_1_706)) (nat_lit 0) ((by decide +kernel)) ec11169_4270_1_1305

private theorem ec11169_4270_1_1324 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) ec11169_4270_1_913 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.add ec11169_4270_1_1019 ec11169_4270_1_913) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1169 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_1019 ec11169_4270_1_913 Bool.false Bool.false (ec11169_4270_1_1308 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1325 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec11169_4270_1_79 ec11169_4270_1_34)) (Nat.add ec11169_4270_1_737 ec11169_4270_1_740) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) ec11169_4270_1_79 ec11169_4270_1_34 ec11169_4270_1_737 ec11169_4270_1_740 (ec11169_4270_1_1166 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_35 ec11169_4270_1_729 (nat_lit 6) (ec11169_4270_1_1162 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_407 ec11169_4270_1_35 (ec11169_4270_1_1081 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4270_1_1230 K ec_h0 ec_h1 sa Q s C sz nw))) (ec11169_4270_1_1162 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_437 ec11169_4270_1_34 (ec11169_4270_1_1088 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4270_1_1227 K ec_h0 ec_h1 sa Q s C sz nw))

private theorem ec11169_4270_1_1333 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_743 K ec_h0 ec_h1 Q) (Nat.add ec11169_4270_1_253 ec11169_4270_1_323) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec11169_4270_1_743 K ec_h0 ec_h1 Q) ec11169_4270_1_129 ec11169_4270_1_307 ec11169_4270_1_253 ec11169_4270_1_323 (ec11169_4270_1_763 K ec_h0 ec_h1 Q ec11169_4270_1_86 ec11169_4270_1_172 (nat_lit 3519) (ec11169_4270_1_749 K ec_h0 ec_h1 Q (nat_lit 1) ec11169_4270_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec11169_4270_1_1085 K ec_h0 ec_h1 Q))) (ec11169_4270_1_770 K ec_h0 ec_h1 Q ec11169_4270_1_222 ec11169_4270_1_288 (nat_lit 256) (ec11169_4270_1_742 K ec_h0 ec_h1 Q ec11169_4270_1_18 ec11169_4270_1_222 ec11169_4270_1_282 (ec11169_4270_1_1044 K ec_h0 ec_h1 Q))) ec11169_4270_1_1321

private theorem ec11169_4270_1_1334 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_743 K ec_h0 ec_h1 Q) ec11169_4270_1_511 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_743 K ec_h0 ec_h1 Q) (Nat.add ec11169_4270_1_484 ec11169_4270_1_511) (Bool.or Bool.true Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec11169_4270_1_743 K ec_h0 ec_h1 Q) ec11169_4270_1_484 ec11169_4270_1_511 Bool.true Bool.false (ec11169_4270_1_1333 K ec_h0 ec_h1 Q)

private theorem ec11169_4270_1_1335 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec11169_4270_1_136 nw) ec11169_4270_1_459) (Nat.add ec11169_4270_1_827 ec11169_4270_1_655) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (ec11169_4270_1_136 nw) ec11169_4270_1_459 ec11169_4270_1_827 ec11169_4270_1_655 (ec11169_4270_1_1161 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_503 (ec11169_4270_1_136 nw) (ec11169_4270_1_1124 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4270_1_1214 K ec_h0 ec_h1 sa Q s C sz nw)) (ec11169_4270_1_1271 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1336 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) ec11169_4270_1_36 ec11169_4270_1_716 → @Eq Real ec11169_4270_1_36 ec11169_4270_1_235 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.add ec11169_4270_1_971 ec11169_4270_1_716) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1171 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_235 ec11169_4270_1_36 ec11169_4270_1_971 ec11169_4270_1_716 (ec11169_4270_1_1325 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1342 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), @Eq Real (ec11169_4270_1_414 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4270_1_366 K ec_h0 ec_h1 sa Q s C sz) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.add ec11169_4270_1_802 ec11169_4270_1_619) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1167 K ec_h0 ec_h1 sa Q s C sz nw (ec11169_4270_1_414 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4270_1_366 K ec_h0 ec_h1 sa Q s C sz) ec11169_4270_1_802 ec11169_4270_1_619 (ec11169_4270_1_1162 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_481 (ec11169_4270_1_414 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4270_1_1118 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4270_1_1217 K ec_h0 ec_h1 sa Q s C sz nw)) (ec11169_4270_1_1269 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1348 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.add ec11169_4270_1_802 ec11169_4270_1_619) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1342 K ec_h0 ec_h1 sa Q s C sz nw (ec11169_4270_1_678 K ec_h0 ec_h1 sa Q s C sz)

private theorem ec11169_4270_1_1356 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_743 K ec_h0 ec_h1 Q) (Nat.add ec11169_4270_1_484 ec11169_4270_1_511) (Bool.or Bool.true Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_4270_1_1334 K ec_h0 ec_h1 Q (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec11169_4270_1_743 K ec_h0 ec_h1 Q) ec11169_4270_1_491 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec11169_4270_1_743 K ec_h0 ec_h1 Q) ec11169_4270_1_222 (ec11169_4270_1_217 K ec_h0 ec_h1 Q) ec11169_4270_1_250 ec11169_4270_1_326 (ec11169_4270_1_749 K ec_h0 ec_h1 Q ec11169_4270_1_18 ec11169_4270_1_222 ec11169_4270_1_282 (ec11169_4270_1_1044 K ec_h0 ec_h1 Q)) (ec11169_4270_1_742 K ec_h0 ec_h1 Q ec11169_4270_1_60 (ec11169_4270_1_217 K ec_h0 ec_h1 Q) ec11169_4270_1_496 (ec11169_4270_1_753 K ec_h0 ec_h1 Q)) (ec11169_4270_1_1205 K ec_h0 ec_h1 sa Q s C sz)))

private theorem ec11169_4270_1_1357 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.mul (Nat.succ (nat_lit 6399)) ec11169_4270_1_930) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1164 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_930 Bool.false (nat_lit 6399) (ec11169_4270_1_1348 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1360 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C), @LT.lt Real Real.instLT ec11169_4270_1_129 (ec11169_4270_1_311 K ec_h0 ec_h1 Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_4270_1_171 (ec11169_4270_1_685 K ec_h0 ec_h1 Q) ec11169_4270_1_772 ec11169_4270_1_129 (ec11169_4270_1_311 K ec_h0 ec_h1 Q) ec11169_4270_1_277 ec11169_4270_1_371 (ec11169_4270_1_770 K ec_h0 ec_h1 Q ec11169_4270_1_86 ec11169_4270_1_196 (nat_lit 3519) (ec11169_4270_1_742 K ec_h0 ec_h1 Q (nat_lit 1) ec11169_4270_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec11169_4270_1_1085 K ec_h0 ec_h1 Q))) (ec11169_4270_1_763 K ec_h0 ec_h1 Q (ec11169_4270_1_217 K ec_h0 ec_h1 Q) ec11169_4270_1_317 (nat_lit 256) (ec11169_4270_1_749 K ec_h0 ec_h1 Q ec11169_4270_1_60 (ec11169_4270_1_217 K ec_h0 ec_h1 Q) ec11169_4270_1_496 (ec11169_4270_1_753 K ec_h0 ec_h1 Q))) (nat_lit 0) ((by decide +kernel)) (ec11169_4270_1_1356 K ec_h0 ec_h1 sa Q s C sz)

private theorem ec11169_4270_1_1361 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) ec11169_4270_1_977 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.add ec11169_4270_1_940 ec11169_4270_1_977) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1169 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_940 ec11169_4270_1_977 Bool.false Bool.false (ec11169_4270_1_1357 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1365 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), @Eq Real ec11169_4270_1_222 ec11169_4270_1_36 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.add ec11169_4270_1_708 ec11169_4270_1_679) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1171 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_36 ec11169_4270_1_222 ec11169_4270_1_708 ec11169_4270_1_679 (ec11169_4270_1_1162 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_397 ec11169_4270_1_36 (ec11169_4270_1_1071 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4270_1_1235 K ec_h0 ec_h1 sa Q s C sz nw)) (ec11169_4270_1_1161 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_254 ec11169_4270_1_222 (ec11169_4270_1_1037 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4270_1_1242 K ec_h0 ec_h1 sa Q s C sz nw))

private theorem ec11169_4270_1_1366 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.add ec11169_4270_1_708 ec11169_4270_1_679) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1365 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_433

private theorem ec11169_4270_1_1368 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_789 K ec_h0 ec_h1 sa Q s C sz) (Nat.add ec11169_4270_1_253 ec11169_4270_1_379) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec11169_4270_1_789 K ec_h0 ec_h1 sa Q s C sz) ec11169_4270_1_129 (ec11169_4270_1_311 K ec_h0 ec_h1 Q) ec11169_4270_1_253 ec11169_4270_1_379 (ec11169_4270_1_820 K ec_h0 ec_h1 sa Q s C sz ec11169_4270_1_86 ec11169_4270_1_172 (nat_lit 3519) (ec11169_4270_1_793 K ec_h0 ec_h1 sa Q s C sz (nat_lit 1) ec11169_4270_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec11169_4270_1_1094 K ec_h0 ec_h1 sa Q s C sz))) (ec11169_4270_1_811 K ec_h0 ec_h1 sa Q s C sz (ec11169_4270_1_217 K ec_h0 ec_h1 Q) ec11169_4270_1_326 (nat_lit 256) (ec11169_4270_1_788 K ec_h0 ec_h1 sa Q s C sz ec11169_4270_1_60 (ec11169_4270_1_217 K ec_h0 ec_h1 Q) (ec11169_4270_1_535 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4270_1_797 K ec_h0 ec_h1 sa Q s C sz))) (ec11169_4270_1_1360 K ec_h0 ec_h1 sa Q s C sz)

private theorem ec11169_4270_1_1369 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.mul (Nat.succ (nat_lit 249599)) ec11169_4270_1_906) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1164 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_906 Bool.false (nat_lit 249599) (ec11169_4270_1_1366 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1371 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_789 K ec_h0 ec_h1 sa Q s C sz) ec11169_4270_1_517 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_789 K ec_h0 ec_h1 sa Q s C sz) (Nat.add ec11169_4270_1_499 ec11169_4270_1_517) (Bool.or Bool.true Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec11169_4270_1_789 K ec_h0 ec_h1 sa Q s C sz) ec11169_4270_1_499 ec11169_4270_1_517 Bool.true Bool.false (ec11169_4270_1_1368 K ec_h0 ec_h1 sa Q s C sz)

private theorem ec11169_4270_1_1372 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), @LE.le Real Real.instLE ec11169_4270_1_222 (ec11169_4270_1_217 K ec_h0 ec_h1 Q) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.add ec11169_4270_1_683 ec11169_4270_1_696) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1170 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_222 (ec11169_4270_1_217 K ec_h0 ec_h1 Q) ec11169_4270_1_683 ec11169_4270_1_696 (ec11169_4270_1_1162 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_254 ec11169_4270_1_222 (ec11169_4270_1_1037 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4270_1_1242 K ec_h0 ec_h1 sa Q s C sz nw)) (ec11169_4270_1_1161 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_361 (ec11169_4270_1_217 K ec_h0 ec_h1 Q) (ec11169_4270_1_1055 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4270_1_1239 K ec_h0 ec_h1 sa Q s C sz nw))

private theorem ec11169_4270_1_1373 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), @LE.le Real Real.instLE ec11169_4270_1_464 ec11169_4270_1_78 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.add ec11169_4270_1_658 ec11169_4270_1_774) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1289 K ec_h0 ec_h1 sa Q s C sz nw (ec11169_4270_1_1168 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_39 ec11169_4270_1_767 (nat_lit 256) (ec11169_4270_1_1161 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_448 ec11169_4270_1_39 (ec11169_4270_1_1099 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4270_1_1223 K ec_h0 ec_h1 sa Q s C sz nw)))

private theorem ec11169_4270_1_1374 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.add ec11169_4270_1_658 ec11169_4270_1_774) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1373 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_312

private theorem ec11169_4270_1_1375 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), @Eq Real ec11169_4270_1_35 ec11169_4270_1_453 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.add ec11169_4270_1_640 ec11169_4270_1_728) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1273 K ec_h0 ec_h1 sa Q s C sz nw (ec11169_4270_1_1161 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_407 ec11169_4270_1_35 (ec11169_4270_1_1081 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4270_1_1230 K ec_h0 ec_h1 sa Q s C sz nw))

private theorem ec11169_4270_1_1376 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.add ec11169_4270_1_640 ec11169_4270_1_728) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1375 K ec_h0 ec_h1 sa Q s C sz nw (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

private theorem ec11169_4270_1_1377 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.mul (Nat.succ (nat_lit 5849)) ec11169_4270_1_937) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1164 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_937 Bool.false (nat_lit 5849) (ec11169_4270_1_1374 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1379 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.add ec11169_4270_1_683 ec11169_4270_1_696) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1372 K ec_h0 ec_h1 sa Q s C sz nw (ec11169_4270_1_1205 K ec_h0 ec_h1 sa Q s C sz)

private theorem ec11169_4270_1_1380 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.mul (Nat.succ (nat_lit 1497599)) ec11169_4270_1_893) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1164 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_893 Bool.false (nat_lit 1497599) (ec11169_4270_1_1376 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1381 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) ec11169_4270_1_646 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.add ec11169_4270_1_954 ec11169_4270_1_646) (Bool.or Bool.false Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1169 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_954 ec11169_4270_1_646 Bool.false Bool.true (ec11169_4270_1_1377 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1382 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.mul (Nat.succ (nat_lit 249599)) ec11169_4270_1_899) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1164 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_899 Bool.false (nat_lit 249599) (ec11169_4270_1_1379 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1383 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_789 K ec_h0 ec_h1 sa Q s C sz) (Nat.add ec11169_4270_1_499 ec11169_4270_1_517) (Bool.or Bool.true Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_4270_1_1371 K ec_h0 ec_h1 sa Q s C sz (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec11169_4270_1_789 K ec_h0 ec_h1 sa Q s C sz) ec11169_4270_1_486 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec11169_4270_1_789 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4270_1_217 K ec_h0 ec_h1 Q) (ec11169_4270_1_366 K ec_h0 ec_h1 sa Q s C sz) ec11169_4270_1_317 ec11169_4270_1_288 (ec11169_4270_1_793 K ec_h0 ec_h1 sa Q s C sz ec11169_4270_1_60 (ec11169_4270_1_217 K ec_h0 ec_h1 Q) (ec11169_4270_1_535 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4270_1_797 K ec_h0 ec_h1 sa Q s C sz)) (ec11169_4270_1_788 K ec_h0 ec_h1 sa Q s C sz ec11169_4270_1_18 (ec11169_4270_1_366 K ec_h0 ec_h1 sa Q s C sz) ec11169_4270_1_282 (ec11169_4270_1_1054 K ec_h0 ec_h1 sa Q s C sz)) (ec11169_4270_1_1207 K ec_h0 ec_h1 sa Q s C sz)))

private theorem ec11169_4270_1_1390 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), @LE.le Real Real.instLE (ec11169_4270_1_217 K ec_h0 ec_h1 Q) (ec11169_4270_1_366 K ec_h0 ec_h1 sa Q s C sz) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.add ec11169_4270_1_701 ec11169_4270_1_619) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1170 K ec_h0 ec_h1 sa Q s C sz nw (ec11169_4270_1_217 K ec_h0 ec_h1 Q) (ec11169_4270_1_366 K ec_h0 ec_h1 sa Q s C sz) ec11169_4270_1_701 ec11169_4270_1_619 (ec11169_4270_1_1162 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_361 (ec11169_4270_1_217 K ec_h0 ec_h1 Q) (ec11169_4270_1_1055 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4270_1_1239 K ec_h0 ec_h1 sa Q s C sz nw)) (ec11169_4270_1_1269 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1391 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C), @LT.lt Real Real.instLT ec11169_4270_1_129 (ec11169_4270_1_404 K ec_h0 ec_h1 sa Q s C sz) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_4270_1_171 (ec11169_4270_1_715 K ec_h0 ec_h1 sa Q s C sz) (Nat.add ec11169_4270_1_499 ec11169_4270_1_517) ec11169_4270_1_129 (ec11169_4270_1_404 K ec_h0 ec_h1 sa Q s C sz) ec11169_4270_1_277 (Nat.mul (nat_lit 256) ec11169_4270_1_250) (ec11169_4270_1_811 K ec_h0 ec_h1 sa Q s C sz ec11169_4270_1_86 ec11169_4270_1_196 (nat_lit 3519) (ec11169_4270_1_788 K ec_h0 ec_h1 sa Q s C sz (nat_lit 1) ec11169_4270_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec11169_4270_1_1094 K ec_h0 ec_h1 sa Q s C sz))) (ec11169_4270_1_820 K ec_h0 ec_h1 sa Q s C sz (ec11169_4270_1_366 K ec_h0 ec_h1 sa Q s C sz) ec11169_4270_1_250 (nat_lit 256) (ec11169_4270_1_793 K ec_h0 ec_h1 sa Q s C sz ec11169_4270_1_18 (ec11169_4270_1_366 K ec_h0 ec_h1 sa Q s C sz) ec11169_4270_1_282 (ec11169_4270_1_1054 K ec_h0 ec_h1 sa Q s C sz))) (nat_lit 0) ((by decide +kernel)) (ec11169_4270_1_1383 K ec_h0 ec_h1 sa Q s C sz)

private theorem ec11169_4270_1_1394 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.add ec11169_4270_1_701 ec11169_4270_1_619) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1390 K ec_h0 ec_h1 sa Q s C sz nw (ec11169_4270_1_1207 K ec_h0 ec_h1 sa Q s C sz)

private theorem ec11169_4270_1_1395 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_860 K ec_h0 ec_h1 sa Q s C sz) (Nat.add ec11169_4270_1_275 ec11169_4270_1_348) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec11169_4270_1_860 K ec_h0 ec_h1 sa Q s C sz) ec11169_4270_1_129 (ec11169_4270_1_404 K ec_h0 ec_h1 sa Q s C sz) ec11169_4270_1_275 ec11169_4270_1_348 (ec11169_4270_1_867 K ec_h0 ec_h1 sa Q s C sz ec11169_4270_1_86 ec11169_4270_1_167 (nat_lit 3519) (ec11169_4270_1_858 K ec_h0 ec_h1 sa Q s C sz (nat_lit 1) ec11169_4270_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 605024)) (ec11169_4270_1_1116 K ec_h0 ec_h1 sa Q s C sz))) (ec11169_4270_1_864 K ec_h0 ec_h1 sa Q s C sz (ec11169_4270_1_366 K ec_h0 ec_h1 sa Q s C sz) ec11169_4270_1_283 (nat_lit 256) (ec11169_4270_1_856 K ec_h0 ec_h1 sa Q s C sz ec11169_4270_1_3 (ec11169_4270_1_366 K ec_h0 ec_h1 sa Q s C sz) ec11169_4270_1_267 (ec11169_4270_1_1083 K ec_h0 ec_h1 sa Q s C sz))) (ec11169_4270_1_1391 K ec_h0 ec_h1 sa Q s C sz)

private theorem ec11169_4270_1_1396 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_860 K ec_h0 ec_h1 sa Q s C sz) (Nat.mul (Nat.succ (nat_lit 39)) ec11169_4270_1_490) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_4270_1_868 K ec_h0 ec_h1 sa Q s C sz ec11169_4270_1_490 Bool.true (nat_lit 39) (ec11169_4270_1_1395 K ec_h0 ec_h1 sa Q s C sz)

private theorem ec11169_4270_1_1400 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_860 K ec_h0 ec_h1 sa Q s C sz) ec11169_4270_1_536 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_860 K ec_h0 ec_h1 sa Q s C sz) (Nat.add ec11169_4270_1_519 ec11169_4270_1_536) (Bool.or Bool.true Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec11169_4270_1_860 K ec_h0 ec_h1 sa Q s C sz) ec11169_4270_1_519 ec11169_4270_1_536 Bool.true Bool.false (ec11169_4270_1_1396 K ec_h0 ec_h1 sa Q s C sz)

private theorem ec11169_4270_1_1402 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.mul (Nat.succ (nat_lit 249599)) ec11169_4270_1_873) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1164 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_873 Bool.false (nat_lit 249599) (ec11169_4270_1_1394 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1403 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), @Eq Real ec11169_4270_1_36 ec11169_4270_1_235 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.add ec11169_4270_1_971 ec11169_4270_1_716) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1336 K ec_h0 ec_h1 sa Q s C sz nw (ec11169_4270_1_1161 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_397 ec11169_4270_1_36 (ec11169_4270_1_1071 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4270_1_1235 K ec_h0 ec_h1 sa Q s C sz nw))

private theorem ec11169_4270_1_1404 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.add ec11169_4270_1_971 ec11169_4270_1_716) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1403 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_308

private theorem ec11169_4270_1_1406 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), @Eq Real (ec11169_4270_1_557 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4270_1_400 K ec_h0 ec_h1 sa Q s C sz) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.add ec11169_4270_1_638 ec11169_4270_1_670) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1303 K ec_h0 ec_h1 sa Q s C sz nw (ec11169_4270_1_1161 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_174 (ec11169_4270_1_557 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4270_1_934 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4270_1_1243 K ec_h0 ec_h1 sa Q s C sz nw))

private theorem ec11169_4270_1_1407 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.add ec11169_4270_1_638 ec11169_4270_1_670) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1406 K ec_h0 ec_h1 sa Q s C sz nw (ec11169_4270_1_467 K ec_h0 ec_h1 sa Q s C sz)

private theorem ec11169_4270_1_1411 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) ec11169_4270_1_1026 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.add ec11169_4270_1_882 ec11169_4270_1_1026) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1169 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_882 ec11169_4270_1_1026 Bool.false Bool.false (ec11169_4270_1_1402 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1412 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_860 K ec_h0 ec_h1 sa Q s C sz) (Nat.add ec11169_4270_1_519 ec11169_4270_1_536) (Bool.or Bool.true Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_4270_1_1400 K ec_h0 ec_h1 sa Q s C sz (ec11169_4270_1_868 K ec_h0 ec_h1 sa Q s C sz ec11169_4270_1_509 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec11169_4270_1_860 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4270_1_400 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4270_1_557 K ec_h0 ec_h1 sa Q s C sz) ec11169_4270_1_336 ec11169_4270_1_352 (ec11169_4270_1_867 K ec_h0 ec_h1 sa Q s C sz (ec11169_4270_1_366 K ec_h0 ec_h1 sa Q s C sz) ec11169_4270_1_251 (nat_lit 40) (ec11169_4270_1_858 K ec_h0 ec_h1 sa Q s C sz ec11169_4270_1_3 (ec11169_4270_1_366 K ec_h0 ec_h1 sa Q s C sz) ec11169_4270_1_267 (ec11169_4270_1_1083 K ec_h0 ec_h1 sa Q s C sz))) (ec11169_4270_1_856 K ec_h0 ec_h1 sa Q s C sz ec11169_4270_1_45 (ec11169_4270_1_557 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4270_1_542 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4270_1_853 K ec_h0 ec_h1 sa Q s C sz)) (ec11169_4270_1_467 K ec_h0 ec_h1 sa Q s C sz)))

private theorem ec11169_4270_1_1414 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.mul (Nat.succ (nat_lit 249599)) ec11169_4270_1_1048) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1164 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_1048 Bool.false (nat_lit 249599) (ec11169_4270_1_1404 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1415 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.mul (Nat.succ (nat_lit 6399)) ec11169_4270_1_871) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1164 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_871 Bool.false (nat_lit 6399) (ec11169_4270_1_1407 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1419 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) ec11169_4270_1_931 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.add ec11169_4270_1_875 ec11169_4270_1_931) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1169 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_875 ec11169_4270_1_931 Bool.false Bool.false (ec11169_4270_1_1415 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1421 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) ec11169_4270_1_903 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.add ec11169_4270_1_1052 ec11169_4270_1_903) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1169 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_1052 ec11169_4270_1_903 Bool.false Bool.false (ec11169_4270_1_1414 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1423 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C), @LT.lt Real Real.instLT ec11169_4270_1_134 (ec11169_4270_1_597 K ec_h0 ec_h1 sa Q s C sz) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 605024) ec11169_4270_1_104 (ec11169_4270_1_842 K ec_h0 ec_h1 sa Q s C sz) (Nat.add ec11169_4270_1_519 ec11169_4270_1_536) ec11169_4270_1_134 (ec11169_4270_1_597 K ec_h0 ec_h1 sa Q s C sz) (Nat.mul (nat_lit 17595) ec11169_4270_1_185) (Nat.mul (nat_lit 32) ec11169_4270_1_328) (ec11169_4270_1_864 K ec_h0 ec_h1 sa Q s C sz ec11169_4270_1_86 ec11169_4270_1_185 (nat_lit 17595) (ec11169_4270_1_856 K ec_h0 ec_h1 sa Q s C sz (nat_lit 1) ec11169_4270_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 605024)) (ec11169_4270_1_1116 K ec_h0 ec_h1 sa Q s C sz))) (ec11169_4270_1_867 K ec_h0 ec_h1 sa Q s C sz (ec11169_4270_1_557 K ec_h0 ec_h1 sa Q s C sz) ec11169_4270_1_328 (nat_lit 32) (ec11169_4270_1_858 K ec_h0 ec_h1 sa Q s C sz ec11169_4270_1_45 (ec11169_4270_1_557 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4270_1_542 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4270_1_853 K ec_h0 ec_h1 sa Q s C sz))) (nat_lit 7) ((by decide +kernel)) (ec11169_4270_1_1412 K ec_h0 ec_h1 sa Q s C sz)

private theorem ec11169_4270_1_1426 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), @LT.lt Real Real.instLT ec11169_4270_1_143 ec11169_4270_1_463 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.add ec11169_4270_1_606 ec11169_4270_1_659) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1310 K ec_h0 ec_h1 sa Q s C sz nw (ec11169_4270_1_1272 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1427 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.add ec11169_4270_1_606 ec11169_4270_1_659) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1426 K ec_h0 ec_h1 sa Q s C sz nw OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

private theorem ec11169_4270_1_1429 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), @LE.le Real Real.instLE (ec11169_4270_1_557 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4270_1_579 nw) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.add ec11169_4270_1_674 ec11169_4270_1_964) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1170 K ec_h0 ec_h1 sa Q s C sz nw (ec11169_4270_1_557 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4270_1_579 nw) ec11169_4270_1_674 ec11169_4270_1_964 (ec11169_4270_1_1162 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_174 (ec11169_4270_1_557 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4270_1_934 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4270_1_1243 K ec_h0 ec_h1 sa Q s C sz nw)) (ec11169_4270_1_1335 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1433 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.mul (Nat.succ (nat_lit 49596)) ec11169_4270_1_849) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1164 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_849 Bool.true (nat_lit 49596) (ec11169_4270_1_1427 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1435 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_973 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.add ec11169_4270_1_341 ec11169_4270_1_430) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_979 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_134 (ec11169_4270_1_597 K ec_h0 ec_h1 sa Q s C sz) ec11169_4270_1_341 ec11169_4270_1_430 (ec11169_4270_1_983 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_86 ec11169_4270_1_241 (nat_lit 17595) (ec11169_4270_1_975 K ec_h0 ec_h1 sa Q s C sz nw (nat_lit 1) ec11169_4270_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 708920)) (ec11169_4270_1_1178 K ec_h0 ec_h1 sa Q s C sz nw))) (ec11169_4270_1_982 K ec_h0 ec_h1 sa Q s C sz nw (ec11169_4270_1_557 K ec_h0 ec_h1 sa Q s C sz) ec11169_4270_1_412 (nat_lit 32) (ec11169_4270_1_974 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_99 (ec11169_4270_1_557 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4270_1_752 nw) (ec11169_4270_1_969 K ec_h0 ec_h1 sa Q s C sz nw))) (ec11169_4270_1_1423 K ec_h0 ec_h1 sa Q s C sz)

private theorem ec11169_4270_1_1439 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_973 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.mul (Nat.succ (nat_lit 9)) ec11169_4270_1_594) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_984 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_594 Bool.true (nat_lit 9) (ec11169_4270_1_1435 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1442 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_973 K ec_h0 ec_h1 sa Q s C sz nw) ec11169_4270_1_751 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_973 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.add ec11169_4270_1_621 ec11169_4270_1_751) (Bool.or Bool.true Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_986 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_621 ec11169_4270_1_751 Bool.true Bool.false (ec11169_4270_1_1439 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1444 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) ec11169_4270_1_1029 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.add ec11169_4270_1_869 ec11169_4270_1_1029) (Bool.or Bool.true Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1169 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_869 ec11169_4270_1_1029 Bool.true Bool.false (ec11169_4270_1_1433 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1464 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.add ec11169_4270_1_940 ec11169_4270_1_977) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1361 K ec_h0 ec_h1 sa Q s C sz nw (ec11169_4270_1_1316 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1469 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) ec11169_4270_1_1064 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.add ec11169_4270_1_1078 ec11169_4270_1_1064) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1169 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_1078 ec11169_4270_1_1064 Bool.false Bool.false (ec11169_4270_1_1464 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1472 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.add ec11169_4270_1_954 ec11169_4270_1_646) (Bool.or Bool.false Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1381 K ec_h0 ec_h1 sa Q s C sz nw (ec11169_4270_1_1319 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1475 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.add ec11169_4270_1_1019 ec11169_4270_1_913) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1324 K ec_h0 ec_h1 sa Q s C sz nw (ec11169_4270_1_1382 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1476 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.add ec11169_4270_1_869 ec11169_4270_1_1029) (Bool.or Bool.true Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1444 K ec_h0 ec_h1 sa Q s C sz nw (ec11169_4270_1_1164 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_1027 Bool.false (nat_lit 6399) (ec11169_4270_1_1171 K ec_h0 ec_h1 sa Q s C sz nw (ec11169_4270_1_495 K ec_h0 ec_h1 sa Q s C) (ec11169_4270_1_520 K ec_h0 ec_h1 sa Q s C) ec11169_4270_1_836 ec11169_4270_1_773 (ec11169_4270_1_1162 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_523 (ec11169_4270_1_495 K ec_h0 ec_h1 sa Q s C) (ec11169_4270_1_1144 K ec_h0 ec_h1 sa Q s C sz nw) (ec11169_4270_1_1160 K ec_h0 ec_h1 sa Q s C sz nw)) (ec11169_4270_1_1161 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_461 (ec11169_4270_1_520 K ec_h0 ec_h1 sa Q s C) (ec11169_4270_1_1107 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4270_1_1221 K ec_h0 ec_h1 sa Q s C sz nw)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec11169_4270_1_494 K ec_h0 ec_h1 sa Q s C) (ec11169_4270_1_474 K ec_h0 ec_h1 sa Q s C) (ec11169_4270_1_399 K ec_h0 ec_h1 sa Q s C))))

private theorem ec11169_4270_1_1478 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (d : @OAI.NumberTheory.ExtendedRiemannHypothesis.Digit (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa s) (nw : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.add ec11169_4270_1_882 ec11169_4270_1_1026) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (d : @OAI.NumberTheory.ExtendedRiemannHypothesis.Digit (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa s) (nw : Nat) ↦ ec11169_4270_1_1411 K ec_h0 ec_h1 sa Q s C sz nw (ec11169_4270_1_1261 K ec_h0 ec_h1 sa Q s C sz d nw)

private theorem ec11169_4270_1_1479 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) ec11169_4270_1_1075 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.add ec11169_4270_1_1038 ec11169_4270_1_1075) (Bool.or Bool.true Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1169 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_1038 ec11169_4270_1_1075 Bool.true Bool.true (ec11169_4270_1_1472 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1483 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (d : @OAI.NumberTheory.ExtendedRiemannHypothesis.Digit (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa s) (nw : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) ec11169_4270_1_1096 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.add ec11169_4270_1_1077 ec11169_4270_1_1096) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (d : @OAI.NumberTheory.ExtendedRiemannHypothesis.Digit (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa s) (nw : Nat) ↦ ec11169_4270_1_1169 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_1077 ec11169_4270_1_1096 Bool.false Bool.false (ec11169_4270_1_1478 K ec_h0 ec_h1 sa Q s C sz d nw)

private theorem ec11169_4270_1_1492 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.add ec11169_4270_1_875 ec11169_4270_1_931) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1419 K ec_h0 ec_h1 sa Q s C sz nw (ec11169_4270_1_1369 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1494 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.add ec11169_4270_1_1052 ec11169_4270_1_903) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1421 K ec_h0 ec_h1 sa Q s C sz nw (ec11169_4270_1_1380 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1495 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) ec11169_4270_1_1080 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.add ec11169_4270_1_1095 ec11169_4270_1_1080) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1169 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_1095 ec11169_4270_1_1080 Bool.false Bool.false (ec11169_4270_1_1494 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1502 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.add ec11169_4270_1_1038 ec11169_4270_1_1075) (Bool.or Bool.true Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1479 K ec_h0 ec_h1 sa Q s C sz nw (ec11169_4270_1_1476 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1503 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) ec11169_4270_1_1130 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.add ec11169_4270_1_1119 ec11169_4270_1_1130) (Bool.or Bool.true Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1169 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_1119 ec11169_4270_1_1130 Bool.true Bool.false (ec11169_4270_1_1502 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1506 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.add ec11169_4270_1_1078 ec11169_4270_1_1064) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1469 K ec_h0 ec_h1 sa Q s C sz nw (ec11169_4270_1_1492 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1507 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.add ec11169_4270_1_1095 ec11169_4270_1_1080) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1495 K ec_h0 ec_h1 sa Q s C sz nw (ec11169_4270_1_1475 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1508 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) ec11169_4270_1_1151 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.add ec11169_4270_1_1152 ec11169_4270_1_1151) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1169 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_1152 ec11169_4270_1_1151 Bool.false Bool.false (ec11169_4270_1_1507 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1515 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.add ec11169_4270_1_1119 ec11169_4270_1_1130) (Bool.or Bool.true Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1503 K ec_h0 ec_h1 sa Q s C sz nw (ec11169_4270_1_1506 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1516 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) ec11169_4270_1_1206 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.add ec11169_4270_1_1201 ec11169_4270_1_1206) (Bool.or Bool.true Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1169 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_1201 ec11169_4270_1_1206 Bool.true Bool.false (ec11169_4270_1_1515 K ec_h0 ec_h1 sa Q s C sz nw)

private theorem ec11169_4270_1_1583 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (d : @OAI.NumberTheory.ExtendedRiemannHypothesis.Digit (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa s), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_4270_1_482 K ec_h0 ec_h1 sa Q s d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (d : @OAI.NumberTheory.ExtendedRiemannHypothesis.Digit (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa s) ↦ ec11169_4270_1_1058 K ec_h0 ec_h1 sa Q s d

private theorem ec11169_4270_1_1584 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_4270_1_589 K ec_h0 ec_h1 sa Q s C sz) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_4270_1_843 K ec_h0 ec_h1 sa Q s C sz

private theorem ec11169_4270_1_1587 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 708920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 708920) ec11169_4270_1_159 (ec11169_4270_1_910 K ec_h0 ec_h1 sa Q s C sz nw) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 708920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 708920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 708920) ec11169_4270_1_159 (ec11169_4270_1_910 K ec_h0 ec_h1 sa Q s C sz nw)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_4270_1_159 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_975 K ec_h0 ec_h1 sa Q s C sz nw

private theorem ec11169_4270_1_1589 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1164 K ec_h0 ec_h1 sa Q s C sz nw

private theorem ec11169_4270_1_1590 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_973 K ec_h0 ec_h1 sa Q s C sz nw) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_973 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_984 K ec_h0 ec_h1 sa Q s C sz nw

private theorem ec11169_4270_1_1591 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 708920) ec11169_4270_1_159 (ec11169_4270_1_910 K ec_h0 ec_h1 sa Q s C sz nw) ec11169_4270_1_99 (ec11169_4270_1_752 nw) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1109 K ec_h0 ec_h1 sa Q s C sz nw

private theorem ec11169_4270_1_1592 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_4270_1_973 K ec_h0 ec_h1 sa Q s C sz nw) ec11169_4270_1_86 ec11169_4270_1_268 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_4270_1_973 K ec_h0 ec_h1 sa Q s C sz nw) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec11169_4270_1_86) (Nat.mul n ec11169_4270_1_268) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1030 K ec_h0 ec_h1 sa Q s C sz nw

private theorem ec11169_4270_1_1593 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 708920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 708920) ec11169_4270_1_159 (ec11169_4270_1_910 K ec_h0 ec_h1 sa Q s C sz nw) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 708920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 708920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 708920) ec11169_4270_1_159 (ec11169_4270_1_910 K ec_h0 ec_h1 sa Q s C sz nw)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_4270_1_159 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_974 K ec_h0 ec_h1 sa Q s C sz nw

private theorem ec11169_4270_1_1595 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 708920) ec11169_4270_1_159 (ec11169_4270_1_910 K ec_h0 ec_h1 sa Q s C sz nw)) ec11169_4270_1_86 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_4270_1_159 (nat_lit 1)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1199 K ec_h0 ec_h1 sa Q s C sz nw

private theorem ec11169_4270_1_1596 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_4270_1_973 K ec_h0 ec_h1 sa Q s C sz nw) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_4270_1_973 K ec_h0 ec_h1 sa Q s C sz nw) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_983 K ec_h0 ec_h1 sa Q s C sz nw

private theorem ec11169_4270_1_1597 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 708920) ec11169_4270_1_159 (ec11169_4270_1_910 K ec_h0 ec_h1 sa Q s C sz nw) ec11169_4270_1_53 ec11169_4270_1_627 :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1150 K ec_h0 ec_h1 sa Q s C sz nw

private theorem ec11169_4270_1_1598 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw nb : Nat), And (@LE.le Real Real.instLE (ec11169_4270_1_40 nw) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_4270_1_691 K ec_h0 ec_h1 sa Q s C sz nb) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_4270_1_40 nw) (ec11169_4270_1_691 K ec_h0 ec_h1 sa Q s C sz nb)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec11169_4270_1_40 nw) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec11169_4270_1_691 K ec_h0 ec_h1 sa Q s C sz nb) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_4270_1_40 nw) (ec11169_4270_1_691 K ec_h0 ec_h1 sa Q s C sz nb))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_4270_1_40 nw) → @LE.le Real Real.instLE (ec11169_4270_1_40 nw) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_4270_1_40 nw) (ec11169_4270_1_691 K ec_h0 ec_h1 sa Q s C sz nb)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_4270_1_691 K ec_h0 ec_h1 sa Q s C sz nb) → @LE.le Real Real.instLE (ec11169_4270_1_691 K ec_h0 ec_h1 sa Q s C sz nb) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_4270_1_40 nw) (ec11169_4270_1_691 K ec_h0 ec_h1 sa Q s C sz nb)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_4270_1_40 nw) (ec11169_4270_1_691 K ec_h0 ec_h1 sa Q s C sz nb)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_4270_1_40 nw) (ec11169_4270_1_691 K ec_h0 ec_h1 sa Q s C sz nb))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_4270_1_40 nw)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_4270_1_691 K ec_h0 ec_h1 sa Q s C sz nb)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_4270_1_40 nw) (ec11169_4270_1_691 K ec_h0 ec_h1 sa Q s C sz nb)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_4270_1_40 nw) (ec11169_4270_1_691 K ec_h0 ec_h1 sa Q s C sz nb))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_4270_1_40 nw)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_4270_1_691 K ec_h0 ec_h1 sa Q s C sz nb)))))))) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw nb : Nat) ↦ ec11169_4270_1_766 K ec_h0 ec_h1 sa Q s C sz nw nb

private theorem ec11169_4270_1_1602 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (d : @OAI.NumberTheory.ExtendedRiemannHypothesis.Digit (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa s) (nw nb : Nat), Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec11169_4270_1_830 K ec_h0 ec_h1 sa Q s C sz nw nb) (ec11169_4270_1_473 K ec_h0 ec_h1 sa Q s d)) → @LT.lt Real Real.instLT (ec11169_4270_1_473 K ec_h0 ec_h1 sa Q s d) (ec11169_4270_1_1599 K ec_h0 ec_h1 sa Q s C sz nw nb) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (d : @OAI.NumberTheory.ExtendedRiemannHypothesis.Digit (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa s) (nw nb : Nat) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec11169_4270_1_830 K ec_h0 ec_h1 sa Q s C sz nw nb) (ec11169_4270_1_473 K ec_h0 ec_h1 sa Q s d))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec11169_4270_1_1599 K ec_h0 ec_h1 sa Q s C sz nw nb) (ec11169_4270_1_473 K ec_h0 ec_h1 sa Q s d) h

private theorem ec11169_4270_1_1603 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (d : @OAI.NumberTheory.ExtendedRiemannHypothesis.Digit (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa s) (nw nb : Nat), Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec11169_4270_1_830 K ec_h0 ec_h1 sa Q s C sz nw nb) (ec11169_4270_1_473 K ec_h0 ec_h1 sa Q s d)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_4270_1_1599 K ec_h0 ec_h1 sa Q s C sz nw nb) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (d : @OAI.NumberTheory.ExtendedRiemannHypothesis.Digit (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa s) (nw nb : Nat) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec11169_4270_1_830 K ec_h0 ec_h1 sa Q s C sz nw nb) (ec11169_4270_1_473 K ec_h0 ec_h1 sa Q s d))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_4270_1_1582 K ec_h0 ec_h1 sa Q s d) (ec11169_4270_1_1599 K ec_h0 ec_h1 sa Q s C sz nw nb) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_4270_1_1582 K ec_h0 ec_h1 sa Q s d) (ec11169_4270_1_1583 K ec_h0 ec_h1 sa Q s d)) (ec11169_4270_1_1602 K ec_h0 ec_h1 sa Q s C sz d nw nb h)

private theorem ec11169_4270_1_1605 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (d : @OAI.NumberTheory.ExtendedRiemannHypothesis.Digit (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa s) (nw nb : Nat), Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec11169_4270_1_830 K ec_h0 ec_h1 sa Q s C sz nw nb) (ec11169_4270_1_473 K ec_h0 ec_h1 sa Q s d)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_4270_1_40 nw) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (d : @OAI.NumberTheory.ExtendedRiemannHypothesis.Digit (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa s) (nw nb : Nat) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec11169_4270_1_830 K ec_h0 ec_h1 sa Q s C sz nw nb) (ec11169_4270_1_473 K ec_h0 ec_h1 sa Q s d))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec11169_4270_1_40 nw) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec11169_4270_1_40 nw) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec11169_4270_1_1599 K ec_h0 ec_h1 sa Q s C sz nw nb) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec11169_4270_1_40 nw) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_4270_1_1594 K ec_h0 ec_h1 sa Q s C sz nb)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec11169_4270_1_1599 K ec_h0 ec_h1 sa Q s C sz nw nb) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec11169_4270_1_1598 K ec_h0 ec_h1 sa Q s C sz nw nb).1 ((ec11169_4270_1_669 K ec_h0 ec_h1 sa Q s C sz nb).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules nb).1 (ec11169_4270_1_1584 K ec_h0 ec_h1 sa Q s C sz))) (ec11169_4270_1_1603 K ec_h0 ec_h1 sa Q s C sz d nw nb h))

private theorem ec11169_4270_1_1607 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_973 K ec_h0 ec_h1 sa Q s C sz nw) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_973 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1590 K ec_h0 ec_h1 sa Q s C sz nw

private theorem ec11169_4270_1_1608 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_4270_1_973 K ec_h0 ec_h1 sa Q s C sz nw) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_4270_1_973 K ec_h0 ec_h1 sa Q s C sz nw) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1596 K ec_h0 ec_h1 sa Q s C sz nw

private theorem ec11169_4270_1_1610 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 708920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 708920) ec11169_4270_1_159 (ec11169_4270_1_910 K ec_h0 ec_h1 sa Q s C sz nw) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 708920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 708920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 708920) ec11169_4270_1_159 (ec11169_4270_1_910 K ec_h0 ec_h1 sa Q s C sz nw)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_4270_1_159 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1587 K ec_h0 ec_h1 sa Q s C sz nw

private theorem ec11169_4270_1_1611 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 708920) ec11169_4270_1_159 (ec11169_4270_1_910 K ec_h0 ec_h1 sa Q s C sz nw) ec11169_4270_1_53 ec11169_4270_1_627 :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1597 K ec_h0 ec_h1 sa Q s C sz nw

private theorem ec11169_4270_1_1612 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 708920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 708920) ec11169_4270_1_159 (ec11169_4270_1_910 K ec_h0 ec_h1 sa Q s C sz nw) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 708920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 708920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 708920) ec11169_4270_1_159 (ec11169_4270_1_910 K ec_h0 ec_h1 sa Q s C sz nw)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_4270_1_159 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1593 K ec_h0 ec_h1 sa Q s C sz nw

private theorem ec11169_4270_1_1614 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_4270_1_973 K ec_h0 ec_h1 sa Q s C sz nw) ec11169_4270_1_86 ec11169_4270_1_268 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_4270_1_973 K ec_h0 ec_h1 sa Q s C sz nw) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec11169_4270_1_86) (Nat.mul n ec11169_4270_1_268) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1592 K ec_h0 ec_h1 sa Q s C sz nw

private theorem ec11169_4270_1_1615 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 708920) ec11169_4270_1_159 (ec11169_4270_1_910 K ec_h0 ec_h1 sa Q s C sz nw)) ec11169_4270_1_86 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_4270_1_159 (nat_lit 1)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1595 K ec_h0 ec_h1 sa Q s C sz nw

private theorem ec11169_4270_1_1617 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 708920) ec11169_4270_1_159 (ec11169_4270_1_910 K ec_h0 ec_h1 sa Q s C sz nw) ec11169_4270_1_99 (ec11169_4270_1_752 nw) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1591 K ec_h0 ec_h1 sa Q s C sz nw

private theorem ec11169_4270_1_1618 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_4270_1_1159 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (nw : Nat) ↦ ec11169_4270_1_1589 K ec_h0 ec_h1 sa Q s C sz nw

private theorem ec11169_4270_1_1621 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (d : @OAI.NumberTheory.ExtendedRiemannHypothesis.Digit (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa s) (nw nb : Nat), Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec11169_4270_1_830 K ec_h0 ec_h1 sa Q s C sz nw nb) (ec11169_4270_1_473 K ec_h0 ec_h1 sa Q s d)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_4270_1_40 nw) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (d : @OAI.NumberTheory.ExtendedRiemannHypothesis.Digit (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa s) (nw nb : Nat) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec11169_4270_1_830 K ec_h0 ec_h1 sa Q s C sz nw nb) (ec11169_4270_1_473 K ec_h0 ec_h1 sa Q s d))) ↦ ec11169_4270_1_1605 K ec_h0 ec_h1 sa Q s C sz d nw nb h

private theorem ec11169_4270_1_1624 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (d : @OAI.NumberTheory.ExtendedRiemannHypothesis.Digit (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa s) (nw nb : Nat), @LE.le Nat instLENat nw (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale.m (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa s) C) → @LE.le Nat instLENat nb (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.B K ec_h0 ec_h1 sa Q s C sz) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) → Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec11169_4270_1_830 K ec_h0 ec_h1 sa Q s C sz nw nb) (ec11169_4270_1_473 K ec_h0 ec_h1 sa Q s d)) → False :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (d : @OAI.NumberTheory.ExtendedRiemannHypothesis.Digit (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa s) (nw nb : Nat) (hw : @LE.le Nat instLENat nw (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale.m (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa s) C)) (hb : @LE.le Nat instLENat nb (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.B K ec_h0 ec_h1 sa Q s C sz) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec11169_4270_1_830 K ec_h0 ec_h1 sa Q s C sz nw nb) (ec11169_4270_1_473 K ec_h0 ec_h1 sa Q s d))) ↦ ec11169_4270_1_1581_q846 K ec_h0 ec_h1 sa Q s C sz d fun (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec11169_4270_1_331 K ec_h0 ec_h1 sa Q s d) (ec11169_4270_1_524 K ec_h0 ec_h1 sa Q s C sz)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 50730772) ec11169_4270_1_552 (ec11169_4270_1_1156 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.add ec11169_4270_1_1201 ec11169_4270_1_1206) (ec11169_4270_1_1516 K ec_h0 ec_h1 sa Q s C sz nw (ec11169_4270_1_1508 K ec_h0 ec_h1 sa Q s C sz nw (ec11169_4270_1_1483 K ec_h0 ec_h1 sa Q s C sz d nw (ec11169_4270_1_1169 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_1042 ec11169_4270_1_968 Bool.false Bool.false (ec11169_4270_1_1618 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_1040 Bool.false (nat_lit 6399) (ec11169_4270_1_1429 K ec_h0 ec_h1 sa Q s C sz nw (ec11169_4270_1_1623_q846 K ec_h0 ec_h1 sa Q s C sz d nw nb hb h h_1))) (ec11169_4270_1_1618 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_963 Bool.false (nat_lit 6399) (ec11169_4270_1_1317 K ec_h0 ec_h1 sa Q s C sz nw (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec11169_4270_1_74 nw) (ec11169_4270_1_497 K ec_h0 ec_h1 sa Q s C) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec11169_4270_1_40 nw) (ec11169_4270_1_470 K ec_h0 ec_h1 sa Q s C) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe nw (ec11169_4270_1_452 K ec_h0 ec_h1 sa Q s C) hw) (ec11169_4270_1_1621 K ec_h0 ec_h1 sa Q s C sz d nw nb h)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec11169_4270_1_74 nw) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revEq (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec11169_4270_1_74 nw) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec11169_4270_1_136 nw) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec11169_4270_1_74 nw) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_4270_1_74 nw)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eq (ec11169_4270_1_136 nw) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec11169_4270_1_74 nw)).1 (ec11169_4270_1_219 (ec11169_4270_1_74 nw) ec11169_4270_1_310 (ec11169_4270_1_149 (ec11169_4270_1_40 nw) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules nw).2 (ec11169_4270_1_1621 K ec_h0 ec_h1 sa Q s C sz d nw nb h)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 351644) ec11169_4270_1_59 (ec11169_4270_1_471 nw) (Nat.add ec11169_4270_1_451 ec11169_4270_1_306) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_4270_1_136 nw) (nat_lit 0) (ec11169_4270_1_83 ec11169_4270_1_22) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec11169_4270_1_545 nw)) (ec11169_4270_1_567 nw ec11169_4270_1_22 (ec11169_4270_1_136 nw) ec11169_4270_1_271 (ec11169_4270_1_561 nw)) (nat_lit 159) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec11169_4270_1_545 nw) ec11169_4270_1_451 ec11169_4270_1_306 Bool.true Bool.true (ec11169_4270_1_571 nw ec11169_4270_1_140 (ec11169_4270_1_223 nw) ec11169_4270_1_169 ec11169_4270_1_245 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec11169_4270_1_545 nw) ec11169_4270_1_86 ec11169_4270_1_96 (nat_lit 87751) (ec11169_4270_1_567 nw (nat_lit 1) ec11169_4270_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 351644)) (ec11169_4270_1_881 nw))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec11169_4270_1_545 nw) (ec11169_4270_1_136 nw) ec11169_4270_1_210 (nat_lit 160) (ec11169_4270_1_550 nw ec11169_4270_1_22 (ec11169_4270_1_136 nw) ec11169_4270_1_271 (ec11169_4270_1_561 nw))) (ec11169_4270_1_295 (ec11169_4270_1_910 K ec_h0 ec_h1 sa Q s C sz nw) (Nat.add ec11169_4270_1_573 ec11169_4270_1_897) ec11169_4270_1_140 (ec11169_4270_1_223 nw) ec11169_4270_1_359 (Nat.mul (nat_lit 160) ec11169_4270_1_392) (ec11169_4270_1_1614 K ec_h0 ec_h1 sa Q s C sz nw (nat_lit 87751) (ec11169_4270_1_1615 K ec_h0 ec_h1 sa Q s C sz nw)) (ec11169_4270_1_1608 K ec_h0 ec_h1 sa Q s C sz nw (ec11169_4270_1_136 nw) ec11169_4270_1_392 (nat_lit 160) (ec11169_4270_1_1610 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_53 (ec11169_4270_1_136 nw) ec11169_4270_1_627 (ec11169_4270_1_1617 K ec_h0 ec_h1 sa Q s C sz nw))) (nat_lit 1) ((by decide +kernel)) (ec11169_4270_1_986 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_573 ec11169_4270_1_897 Bool.true Bool.true (ec11169_4270_1_1607 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_527 Bool.true (nat_lit 63) (ec11169_4270_1_979 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_458 ec11169_4270_1_155 ec11169_4270_1_391 ec11169_4270_1_354 (ec11169_4270_1_1608 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_453 ec11169_4270_1_355 (nat_lit 10) (ec11169_4270_1_1610 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_0 ec11169_4270_1_453 ec11169_4270_1_236 (ec11169_4270_1_1611 K ec_h0 ec_h1 sa Q s C sz nw))) (ec11169_4270_1_1614 K ec_h0 ec_h1 sa Q s C sz nw (nat_lit 7) (ec11169_4270_1_1615 K ec_h0 ec_h1 sa Q s C sz nw)) ec11169_4270_1_1211)) (ec11169_4270_1_1442 K ec_h0 ec_h1 sa Q s C sz nw (ec11169_4270_1_1607 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_732 Bool.false (nat_lit 319) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec11169_4270_1_1616 K ec_h0 ec_h1 sa Q s C sz nw) (ec11169_4270_1_1606 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4270_1_579 nw) ec11169_4270_1_406 ec11169_4270_1_548 (ec11169_4270_1_1610 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_99 (ec11169_4270_1_1606 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4270_1_752 nw) (ec11169_4270_1_969 K ec_h0 ec_h1 sa Q s C sz nw)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec11169_4270_1_1616 K ec_h0 ec_h1 sa Q s C sz nw) (ec11169_4270_1_136 nw) ec11169_4270_1_459 ec11169_4270_1_398 ec11169_4270_1_382 (ec11169_4270_1_1612 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_53 (ec11169_4270_1_136 nw) ec11169_4270_1_627 (ec11169_4270_1_1617 K ec_h0 ec_h1 sa Q s C sz nw)) (ec11169_4270_1_982 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_453 ec11169_4270_1_327 (nat_lit 2) (ec11169_4270_1_1612 K ec_h0 ec_h1 sa Q s C sz nw ec11169_4270_1_0 ec11169_4270_1_453 ec11169_4270_1_236 (ec11169_4270_1_1611 K ec_h0 ec_h1 sa Q s C sz nw)))) (ec11169_4270_1_1623_q846 K ec_h0 ec_h1 sa Q s C sz d nw nb hb h h_1))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec11169_4270_1_545 nw) ec11169_4270_1_184 Bool.true (nat_lit 87750) (ec11169_4270_1_571 nw OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_4270_1_86 (nat_lit 0) ec11169_4270_1_94 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec11169_4270_1_545 nw)) (ec11169_4270_1_550 nw (nat_lit 1) ec11169_4270_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 351644)) (ec11169_4270_1_881 nw)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))))))))))) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma total_error (d : Digit s) (n nw nb : ℕ)
    (hw : nw ≤ s.m ^ C) (hb : nb ≤ (p).B ^ 3) :
    nw * (n * (nb * (p).tol)) ≤ n * (1 / d.R) := by
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
  dsimp only [Params.tol, params] at hb ⊢
  exact (by rename_i ec_h0 ec_h1; exact (@Classical.byContradiction (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec11169_4270_1_830 K ec_h0 ec_h1 sa Q s C sz nw nb) (ec11169_4270_1_473 K ec_h0 ec_h1 sa Q s d)) (ec11169_4270_1_1624 K ec_h0 ec_h1 sa Q s C sz d nw nb hw hb)))

end

end Size

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_View_Basic
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.instFiniteSpace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.comap_encode _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.expand_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_layout_encode _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_layout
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

section
variable [Zero S]

theorem atom_le_center (V : View S X) : atom 0 X ≤ V.center := le_sup_right

@[simp]
theorem has_center_zero (V : View S X) (f : X → A) : V.center.Has 0 f :=
  (has_atom 0 f).mono V.atom_le_center

@[simp]
theorem center_center (V : View S X) : V.center.center = V.center :=
  sup_eq_left.mpr V.atom_le_center

theorem center_prod (V : View S X) (W : View S Y) :
    (V.prod W).center = V.center.prod W.center :=
  ext fun _ _ _ =>
    ⟨fun ⟨⟨l, r⟩, h⟩ =>
      ⟨⟨l, fun e => congrArg Prod.fst (h e)⟩, ⟨r, fun e => congrArg Prod.snd (h e)⟩⟩,
     fun ⟨⟨l, hl⟩, ⟨r, hr⟩⟩ => ⟨⟨l, r⟩, fun e => Prod.ext (hl e) (hr e)⟩⟩

end

/-! ## Separation -/

theorem Separates.mono (h : V.Separates) (he : V ≤ W) : W.Separates :=
  fun _ _ k => h fun s => he (k s)

@[simp]
theorem separates_center [Zero S] (V : View S X) : V.center.Separates :=
  (separates_atom _ _).mono V.atom_le_center

end OAI.NumberTheory.ExtendedRiemannHypothesis.View

/-! ## Compatibility with layout operations -/
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Sig
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Vectors and the controller operation

The pulse starts from one vector of independent lane signals and uses a
controlled permutation of the lanes at every multiplication stage.
`scramble` acts on the actual signals; `permEntry` gives its decomposition
into sums and products. After extending scalars (for the symbolic splits in
the tangent argument) it acts as the ring automorphism `scrambleOver`.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

variable {n : ℕ} {E R S : Type}

variable [CommRing R] [CommRing S]

variable (π : E → Equiv.Perm (Fin n))

theorem scramble_apply_eq_sum (x : Sig n E R) (i : Fin n) :
    scramble π x i = ∑ j, permEntry R π i j * x j := by
  funext e
  simp [scramble, permEntry, ite_mul]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Upgrade_Packet
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Applying job results to seed packets

After bit decomposition and pad preparation, we have the inputs to all the jobs.
We explain, for one packet and one lane, how to use job results (one job per bit).
Scaling and summing over bits gives a packet correction with a tag-test guarantee
that **subtracting it zeroes out** the scaled packet in a neighborhood of horizontal
momentum 1. This uses not only job correctness, but also the bank property (a packet
vanishes outside its output sector and within the sector agrees with a product).

Job results will be obtained at some *later* state, so we allow for that already in
this file.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade

open Birth Resonance Primes NumberField OAI.NumberTheory.Transcendence.Tensor

variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}

variable {Q : DigitPrime K} {s : Scale Q.q sa} {C n : ℕ}

namespace Batch

variable (b : Batch Q s C n)

section
variable (a : b.bank.W) (j : Fin n) (k : b.bits.Bit)

private lemma job_low (i : Fin b.p.B) :
    (b.job a j k).low i = (b.bits.low (b.bank.key a, j, k, i)).x :=
  funext fun _ => (b.bits.low_x ..).symm

lemma held : (b.job a j k).Held b.start.view := by
  refine ⟨(b.valid.holds_y a j).pull_center (f := Prod.fst) (fun _ _ _ h => h.1.1), ?_⟩
  have hb := b.bits.bit_held (b.bank.key a) j k
  have hp := b.bits.pad_held (b.bank.key a) j k
  intro l
  cases l with
  | bit => exact hb
  | pad i => exact hp i
  | low i => exact hb.map₂ (hp i) (fun x y => _ * x + y)

lemma small : (b.job a j k).Small b.η := by
  have le : (b.p.B : ℝ) ^ 2 ≤ (b.p.B : ℝ) ^ 3 := by
    apply pow_le_pow_right₀ _ (by decide)
    exact_mod_cast (le_trans (by decide) b.p.q_lower).trans b.p.B_lower
  refine ⟨fun e => (b.valid.width_y a j _).mono b.sz.width_le, fun l e => ?_⟩
  cases l with
  | bit =>
    simp only [Job.letter, Letter.cost, Nat.cast_zero, zero_mul, add_zero]
    change WidthLE (b.bits.bit (b.bank.key a) j k e) _
    rcases b.bits.bit_idem (b.bank.key a) j k e with h | h <;> rw [h]
    · exact .zero
    · exact WidthLE.one.mono (by positivity)
  | pad i =>
    simp only [Job.letter, Letter.cost, Nat.cast_zero, zero_mul, add_zero]
    exact (b.bits.pad_width (b.bank.key a) j k i e).mono le
  | low i =>
    simp only [Job.letter, Letter.cost, Nat.cast_one, one_mul]
    rw [job_low]
    exact (b.bits.low_width _ _).mono (add_le_add le le_rfl)

end

variable {T : State}

lemma base_le (f : Hom b.start T) : b.base.view.comap (b.back f) ≤ T.center :=
  fun _ _ _ h => (f.map h).1.1

end Batch

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_PL_Cvx
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_finite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_nonempty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

/-! ### Recession -/

open Filter Topology

lemma recession_inf' {s : Finset ι} (hs : s.Nonempty) (f : ι → PL) :
    (s.inf' hs f).recession = s.inf' hs (fun i => (f i).recession) :=
  map_finset_inf' recessionLat hs f

lemma homog_recession (f : PL) : f.recession.Homog := by
  induction f using PL.induction with
  | pair p => rw [recession_pair]; exact Pair.homog _ rfl
  | sup _ _ h k => rw [recession_sup]; exact h.sup k
  | inf _ _ h k => rw [recession_inf]; exact h.inf k

lemma Cvx.recession (hf : f.Cvx) : f.recession.Cvx := by
  induction hf using Cvx.induction with
  | pair p => rw [recession_pair]; exact Pair.cvx _
  | sup _ _ _ _ h k => rw [recession_sup]; exact h.sup k

lemma Homog.exists_inf'_cvx (hf : f.Homog) :
    ∃ (s : Finset PL) (hs : s.Nonempty), (∀ g ∈ s, Cvx g ∧ Homog g) ∧ f = s.inf' hs id := by
  classical
  obtain ⟨s,hs,h,rfl⟩ := f.exists_inf'_cvx
  refine ⟨s.image recession, hs.image _, ?_, ?_⟩
  · intro _ hg
    obtain ⟨g,hg',rfl⟩ := Finset.mem_image.mp hg
    exact ⟨(h _ hg').recession, g.homog_recession⟩
  · rw [← hf.recession_eq, recession_inf', Finset.inf'_image]
    rfl

end PL
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Read_Mask
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.cell_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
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

@[simp] theorem span_vertices (K : Cell) : span K.vertices = K.profile := by simp [span]

variable {ι : Type} [Finite ι] [Nonempty ι] (s : ι → Finset Plane)

theorem le_mask {g : Profile} : g ≤ mask s ↔ ∀ i, g ≤ span (s i) := by
  let := Fintype.ofFinite ι
  simp [mask, Finset.le_inf'_iff]

end Profile

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Comparison_Saturation
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Standalone saturation predicate

See Definition "Full digit circuit" (a:full). Here kept independent
of low signals; just specify the view where we count read cost.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Primes NumberField

lemma Saturation.mono {K : Type} [Field K] [NumberField K] {E : Type} [Finite E]
    {Q : DigitPrime K} {J : ColdPrice (ZMod Q.q)} {C C' : ℕ}
    {sa : ScaleParams} {s : Scale Q.q sa} {d : Digit s} {F : Profile}
    {V : View Plane E} {n : ℕ} {o : Fin n → E → 𝓞 K}
    (h : Saturation Q J C d F V o) (hC : C ≤ C') :
    Saturation Q J C' d F V o := by
  unfold Saturation at *
  have := d.R_pos
  exact le_trans (by gcongr) h

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Comparison_DigitCircuit
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Full digit circuits and digit theorem specification

Similarly to the finite comparison (`Admissible`, `UnboundedGain`),
this is quantified with an explicit constant `C` (the same symbol
for a polynomial degree and for a constant in an estimate, for
simplicity). Also see variations noted in the low and test definitions.

This interface asks for a full circuit for any sufficiently large
lane count (allowed to depend on everything including data which can
vary with scale). This way we will be able to choose the same count
simultaneously for the finite family of circuits in assembly.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Primes NumberField

variable {K : Type} [Field K] [NumberField K]
variable {sa : ScaleParams}

lemma FullDigit.mono {Q : DigitPrime K} {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)}
    {C C' : ℕ} {s : Scale Q.q sa} {d : Digit s} {F : Profile}
    {E : Type} [Finite E] {V : View Plane E}
    {ι : Type} [Fintype ι] {lows : ι → Low Q E} {n : ℕ} {o z : Fin n → E → 𝓞 K}
    (h : FullDigit Q H J C d F V lows o z) (hC : C ≤ C') :
    FullDigit Q H J C' d F V lows o z where
  low := h.low.mono le_rfl (pow_le_pow_right₀ (by exact_mod_cast s.m_pos) hC)
  height i e σ := (h.height i e σ).trans (by
    have := d.one_le_log_R
    split <;> gcongr)
  tag := h.tag
  birth := h.birth.trans (by have := d.R_pos; gcongr)
  peel := h.peel
  standalone := h.standalone.mono hC

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Upgrade_Merge
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_const _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_neg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_pair _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_smul _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.comap_encode _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.expand_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_layout _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Merging the corrected packets

Given corrections for every lane of every packet, we form the output signal. We need
to scramble (label-dependent lane permutation) just as for the original packets.

* Widths don't depend on the number of lanes. There is enough slack for summing over packets.
* The knowledge assertion at profile positive-part-of-horizontal is preserved
  under scrambling because the controlling permutation is held far away.
* For tags, the corrected packets pass tag m around horizontal frequency 1 (the
  `ClockHoriz` band). This allows for a small shift induced by the control signal,
  so we still get tag m at horizontal frequency 1.

Thus these outputs work in a full digit (assuming remaining inputs like price controls).
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade

open Resonance Primes NumberField OAI.NumberTheory.Transcendence.Tensor

variable {K : Type} [Field K] [NumberField K] {n : ℕ} {E : Type} {V : View Plane E}

/-! ### Scrambling -/

section

variable {π : E → Equiv.Perm (Fin n)}
local notation "far" => (1000 : ℝ) • axis
local notation "far'" => (-1000 : ℝ) • axis

/-- If X + Y = Z on momenta and the output horizontal is near 1, either
X pairs high with one of our two distant sites, or Y is in the clock band.
First pass a closed condition to the limit. -/
private lemma trichotomy_aux {X Y Z : Momentum} (h : X.SumsTo Y Z) :
    (↑(1 : ℝ) ≤ X.coord far ∨ ↑(1 : ℝ) ≤ X.coord far') ∨ Y.ClockHoriz ∨
      (Z.s ≤ ↑(0.99 : ℝ) ∨ ↑(1.01 : ℝ) ≤ Z.s) := by
  unfold Momentum.ClockHoriz
  refine h.induction ?_ ?_
  · simp only [Set.ofPred_or, Set.ofPred_and]
    repeat' first
      | apply IsClosed.union
      | apply IsClosed.inter
      | apply isClosed_le <;> fun_prop
  · intro x y
    rw [Momentum.of_s, Momentum.of_s]
    simp only [Momentum.of_coord, real_inner_smul_left, axis_inner,
      PiLp.add_apply, EReal.coe_le_coe_iff]
    refine or_iff_not_imp_left.mpr fun hX => or_iff_not_imp_right.mpr fun hZ => ?_
    push Not at hX hZ
    constructor <;> linarith

private lemma pass_scramble {m : ℕ} {k : Type} [Field k] {A : SpectralAlgebra k m}
    {t : CoreTest K A E} (ht : t.Available V)
    (hpos : V.center.Holds far π) (hneg : V.center.Holds far' π)
    (x : Sig n E (𝓞 K))
    (hx : ∀ j (P : Momentum), P.ClockHoriz → A.Pass m (t.eval (x j)) P)
    (i : Fin n) {Z : Momentum} (hz : Z.s = 1) :
    A.Pass m (t.eval (scramble π x i)) Z := by
  rw [scramble_apply_eq_sum, map_sum]
  refine A.pass_sum fun j _ => ?_
  rw [map_mul]
  intro hfail
  obtain ⟨X, hX, Y, hY, h, _⟩ := A.spec_mul hfail
  have not_high (u : Plane) (hπ : V.center.Holds u π) (hu : ↑(1 : ℝ) ≤ X.coord u) :
      False :=
    have he : V.center.Holds u (permEntry (𝓞 K) π i j) :=
      hπ.map (fun σ => if j = σ.symm i then 1 else 0)
    ht.pass he (lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by norm_num)) hu) hX
  rcases trichotomy_aux h with (high | high) | hY' | bad
  · exact not_high _ hpos high
  · exact not_high _ hneg high
  · exact hx _ _ hY' hY
  · rw [hz, ← EReal.coe_one] at bad
    simp only [EReal.coe_le_coe_iff] at bad
    norm_num at bad

private lemma knows_scramble {q : ℕ} {R : Type} [CommRing R] [Finite R]
    (hpos : V.center.Holds far π) {x : Sig n E R}
    (hx : ∀ j, V.Knows q (x j) (fun P => max (P 0) 0)) (i : Fin n) :
    V.Knows q (scramble π x i) (fun P => max (P 0) 0) := by
  rw [scramble_apply_eq_sum]
  refine View.Knows.sum (fun j _ => ?_)
  have he : V.center.Holds far (permEntry R π i j) :=
    hpos.map (fun σ => if j = σ.symm i then 1 else 0)
  refine (View.Knows.of_holds_single he).mul (hx j) ?_
  intro P Q
  rw [real_inner_smul_left, axis_inner, PiLp.add_apply]
  grind

end

/-! ### Merge -/

variable {sa : ScaleParams} {Q : DigitPrime K} {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)}
  {s : Scale Q.q sa} {C : ℕ} {F : Profile}

/-- Merge the corrected packets to make a full digit. This is applied in the final
state, so all the data (including seed bank) should already be pulled to that state.
Price controls (birth and standalone saturation) and properties of the lows are
checked separately. -/
theorem merge [Finite E] {ι : Type} [Fintype ι] {lows : ι → Low Q E}
    {o : Sig n E (𝓞 K)}
    (sz : Size Q s C)
    (d : Digit s) (hd : ¬ d.low)
    (hF : ApertureProfile F)
    (height : ∀ i e, WidthLE (o i e) ((Real.log d.R) ^ C))
    (bank : SeedBank K n E)
    (valid : bank.Valid Q.q s.m C V o)
    (corr : bank.W → Sig n E (𝓞 K))
    (hc : ∀ a j, Correct Q d sz.B V lows (bank.w a j) (corr a j))
    (low : LowOK V n lows ((s.m : ℝ) * (s.b : ℝ) ^ 10) ((s.m : ℝ) ^ (D C)))
    (birth : H.center V + charge lows ≤
      J.center (V.withLows lows) + n * ((D C : ℝ) / d.R))
    (sat : Saturation Q J (D C) d F (V.withLows lows) o) :
    ∃ z, FullDigit Q H J (D C) d F V lows o z := by
  let total (i : Fin n) := ∑ a, scramble (bank.perm a) (corr a) i
  let z (i : Fin n) := Q.β d.j • o i - total i
  refine ⟨z, low, ?_, ?_, birth, ?_, sat⟩
  · intro i e
    rw [ite_eq_right hd, one_mul]
    have wt : WidthLE (total i e) (d.j * Q.c) := by
      rw [← sub_add_cancel (d.j * Q.c) (sz.B : ℝ)]
      simp only [total, Finset.sum_apply]
      refine WidthLE.sum_of_card (fun a _ => (hc a _).width _) ?_
      rw [Finset.card_univ]
      refine le_trans ?_ sz.poly_le
      exact_mod_cast valid.card_W
    refine (((Q.width_β d.j).mul (height i e)).sub wt).mono ?_
    have nonneg := pow_nonneg (zero_le_one.trans d.one_le_log_R) C
    rw [max_eq_left (by linarith only [nonneg, Q.C_pos])]
    linarith only [sz.margin d]
  · intro k _ A t ht i P _ hs
    have hz : z i = ∑ a, scramble (bank.perm a) (Q.β d.j • bank.w a - corr a) i := by
      dsimp only [z, total]
      rw [valid.eq, Finset.sum_apply, Finset.smul_sum, ← Finset.sum_sub_distrib]
      rfl
    rw [hz, map_sum]
    exact A.pass_sum fun a _ =>
      pass_scramble ht.available (valid.perm_pos a) (valid.perm_neg a) _
        (fun j => (hc a j).tag t ht) i (by rw [Momentum.of_s, hs, EReal.coe_one])
  · intro i
    have perm (a : bank.W) :
        (V.withLows lows).Knows Q.q (Q.red s.N ∘ scramble (bank.perm a) (corr a) i)
          (fun P => max (P 0) 0) :=
      knows_scramble
        ((valid.perm_pos a).mono (View.center_mono (V.le_withLows lows)))
        (fun j => (hc a j).peel) i
    have known := View.Knows.sum (s := Finset.univ) (fun a _ => perm a)
    refine (known.neg.weaken hF.le).congr fun e => ?_
    simp only [z, total, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_sub_cancel_left,
      Pi.neg_apply, Finset.sum_apply, Function.comp_apply, map_neg, map_sum]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade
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
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

theorem push_tmul [Finite X] [Finite Y] (f : X → X') (g : Y → Y')
    (T : X → K) (U : Y → K) :
    push (Prod.map f g) (tmul T U) = tmul (push f T) (push g U) := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  ext ⟨x, y⟩
  rw [push_apply, tmul_apply, push_apply, push_apply, Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x' _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y' _
  by_cases hx : f x' = x <;> by_cases hy : g y' = y <;> simp [hx, hy]

end


/-! ## Expansion -/

variable {S : Type}

theorem Separates.injective {V : View S X} (h : V.Separates) : Function.Injective V.encode :=
  fun x y he => h fun s => (V.rel_layout_encode s x y).mp (congrFun he s)

section
variable [AddCommMonoid K]

theorem Separates.expand_encode {V : View S X} (h : V.Separates) (T : X → K) (x : X) :
    V.expand T (V.encode x) = T x :=
  push_injective _ h.injective T x

theorem Separates.expand_eq_zero {V : View S X} (h : V.Separates) (T : X → K) :
    V.expand T = 0 ↔ T = 0 := by
  constructor
  · intro he
    funext x
    rw [← h.expand_encode T x, he]
    rfl
  · rintro rfl
    exact V.expand_zero

end

end OAI.NumberTheory.ExtendedRiemannHypothesis.View
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_View_Restrictions
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Copy.lot_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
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

namespace OAI.NumberTheory.Transcendence.Tensor.Layout

open OAI.NumberTheory.ExtendedRiemannHypothesis View

variable {S X Y K : Type} [CommRing K] [Finite X] [Finite Y] {R : Subring K}

theorem ires_expand (R : Subring K) (L : Layout S X) (T : X → K) :
    L.IRes R T L.view.layout (L.view.expand T) := by
  simpa only [push_id] using ires_to_expand R T L id (V := L.view) le_rfl

theorem ires_of_expansion (R : Subring K) (L : Layout S X) (T : X → K) :
    L.view.layout.IRes R (L.view.expand T) L T := by
  simpa only [push_id] using ires_of_expand R T L id (V := L.view) le_rfl

end OAI.NumberTheory.Transcendence.Tensor.Layout
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_View_API
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instT2Space _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instTopologicalSpace _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Copy.lot_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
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

section
variable [Finite X] [Finite Y]

theorem cost_view (L : Layout S X) (T : X → K) :
    p.cost L.view T = p.val L T :=
  le_antisymm
    (p.val_le_of_ires p.toFlexPrice.integral_bot (Layout.ires_expand _ L T))
    (p.val_le_of_ires p.toFlexPrice.integral_bot (Layout.ires_of_expansion _ L T))

theorem cost_realize (L : Layout S Y) (f : X → Y) {V : View S X}
    (h : L.view.comap f = V) (T : X → K) :
    p.cost V T = p.val L (push f T) := by
  rw [← h, cost_comap, cost_view]

end

/-! ## Kernels -/

/-! ## Basic values -/

section
variable [Finite X] {V : View S X}

theorem cost_eq_bot {T : X → K} : p.cost V T = ⊥ ↔ V.expand T = 0 :=
  p.val_eq_bot

theorem cost_eq_bot_of_separates (h : V.Separates) {T : X → K} :
    p.cost V T = ⊥ ↔ T = 0 :=
  p.cost_eq_bot.trans (h.expand_eq_zero T)

@[simp]
theorem cost_zero (V : View S X) : p.cost V 0 = ⊥ :=
  p.cost_eq_bot.mpr V.expand_zero

end

/-! ## Products -/

theorem cost_tmul [Finite X] [Finite Y] (V : View S X) (V' : View S Y)
    (T : X → K) (U : Y → K) :
    p.cost (V.prod V') (tmul T U) = p.cost V T + p.cost V' U := by
  have h : (V.layout.prod V'.layout).view.comap (Prod.map V.encode V'.encode) =
      V.prod V' := by ext; simp
  rw [cost_realize _ _ _ h, push_tmul, p.val_tmul]
  rfl

theorem cost_prod_one [Finite X] [Finite Y] (V : View S X) (V' : View S Y) :
    p.cost (V.prod V') 1 = p.cost V 1 + p.cost V' 1 := by
  simpa only [show tmul (1 : X → K) (1 : Y → K) = 1 from
    funext fun _ => one_mul _] using p.cost_tmul V V' 1 1

end Price
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Label_CenteredPrice
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Pricing centered label tensors

Specialize the cost API to a tensor presented as a sum of basis terms,
coefficient one, including a copy of the full label of the term at the
origin (so no cancellation). For any finite nonempty collection of
labels this yields a finite, nonnegative price `Price.center`.

Here we work at the generality of abstract site sets, leaving plane
geometry to later modules.
-/

section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

lemma lift_unbotD {x : WithBot ℝ} (hx : x ≠ ⊥) : (↑(x.unbotD 0) : WithBot ℝ) = x := by
  lift x to ℝ using hx; rfl

namespace Price

variable {S E F K : Type} [Zero S] [Field K] {w : Finset S → ℝ}
  {v : AbsoluteValue K ℝ} (p : Price w v) [Finite E] [Finite F]

lemma cost_center_ne_bot [Nonempty E] (V : View S E) : p.cost V.center 1 ≠ ⊥ :=
  (p.cost_eq_bot_of_separates V.separates_center).not.mpr one_ne_zero

lemma coe_center [Nonempty E] (V : View S E) :
    (↑(p.center V) : WithBot ℝ) = p.cost V.center 1 :=
  lift_unbotD (p.cost_center_ne_bot V)

@[simp]
lemma center_center (V : View S E) : p.center V.center = p.center V := by
  simp [center]

lemma center_prod [Nonempty E] [Nonempty F] (V : View S E) (W : View S F) :
    p.center (V.prod W) = p.center V + p.center W := by
  rw [← WithBot.coe_eq_coe, WithBot.coe_add,
    coe_center, coe_center, coe_center, View.center_prod, cost_prod_one]

end Price
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Birth_Square
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.seg_le _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.seg_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Price.center_center _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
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

theorem Nominal.interval (h : Nominal f b ε) {K : Type} [Field K] (p : ColdPrice K) :
    p.center T.view - p.center S.view ∈ Set.Icc b (b + ε) :=
  h (.id f) p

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
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Birth_Ops
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Fresh labels and extra legs

Constructors and comparison lemmas for birth errors.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Birth
open OAI.NumberTheory.Transcendence.Tensor

variable {S T : State} {b ε : ℝ}

/-! ### Extra legs -/

theorem Square.more (f : Hom S T) (V : View Plane S.E) :
    Square f (S.add V) (T.add _) (f.more V) where
  comm _ := rfl
  pair x _ h := ⟨x, rfl, h⟩
  rel h₁ h₂ := ⟨⟨h₁.1, h₂.1.2⟩, h₁.2⟩

theorem Nominal.more {f : Hom S T} (h : Nominal f b ε) (V : View Plane S.E) :
    Nominal (f.more V) b ε :=
  h.push (Square.more ..)

theorem Born.more {f : Hom S T} (h : Born f ε) (V : View Plane S.E) :
    Born (f.more V) ε :=
  h.push (Square.more ..)

theorem Nominal.interval_more {f : Hom S T} (h : Nominal f b ε) (V : View Plane S.E)
    {K : Type} [Field K] (p : ColdPrice K) :
    p.center (T.view ⊔ V.comap f) - p.center (S.view ⊔ V) ∈ Set.Icc b (b + ε) :=
  (h.more V).interval p

/-! ### Fresh labels -/

end OAI.NumberTheory.ExtendedRiemannHypothesis.Birth
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Seed_Basic
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.instCompactSpace _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.instT2Space _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.instFiniteSpace _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Seed payload basics
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.SeedBank

open NumberField OAI.NumberTheory.Transcendence.Tensor

variable {K : Type} [Field K] [NumberField K] {q m n C : ℕ} {Z : ℝ}
variable {E : Type} {V : View Plane E} {o : Sig n E (𝓞 K)} {S : SeedBank K n E}

/-- Pull the payload along a projection respecting centered views. -/
theorem ValidAt.pull (h : S.ValidAt q m C Z V o)
    {E' : Type} {V' : View Plane E'} {f : E' → E} (hf : V.center.comap f ≤ V'.center) :
    (S.pull f).ValidAt q m C Z V' (fun i ↦ o i ∘ f) :=
  let hf' : V.comap f ≤ V'.center := fun _ _ _ h ↦ (hf h).1
  { h with
    width_x i j e := h.width_x i j _
    width_y i j e := h.width_y i j _
    holds_x i j := (h.holds_x i j).pull hf
    holds_y i j := (h.holds_y i j).pull hf
    perm_pos i := (h.perm_pos i).pull hf
    perm_neg i := (h.perm_neg i).pull hf
    eq := by
      rw [h.eq]
      funext j e
      simp only [Function.comp_apply, Finset.sum_apply]
      rfl
    agree t ht i j P hp := h.agree _ (ht.project hf') i j P hp
    localize t ht i j P hh hp := h.localize _ (ht.project hf') i j P hh hp }

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.SeedBank
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_Geometry_Decompose
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Support representations

Every nonnegative positively homogeneous PL function is
* the support of a cell, if convex (`PL.Cvx`, i.e., represented as a finite
  maximum of affine functions);
* in general, a finite minimum of supports;
* convertible into a support by adding a support (DC).

The DC correction can be taken in common for a finite family.
This is the step needed for common Minkowski addition in the finite-read costs proof.
-/

section
noncomputable section
open scoped Classical RealInnerProductSpace
open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
namespace PL

variable {f : PL}

/-- Every finite-read profile has a list representation. -/
lemma Homog.exists_cell_inf' (hf : f.Homog) (hn : 0 ≤ f) :
    ∃ (s : Finset Cell) (hs : s.Nonempty), f = s.inf' hs Cell.support := by
  obtain ⟨s, hs, h, rfl⟩ := hf.exists_inf'_cvx
  have each (g) (hg : g ∈ s) : ∃ K : Cell, K.support = g :=
    (h g hg).1.exists_cell (h g hg).2 (hn.trans (Finset.inf'_le id hg))
  choose! K hK using each
  refine ⟨s.image K, hs.image _, ?_⟩
  rw [Finset.inf'_image]
  exact (Finset.inf'_congr hs rfl hK).symm

end PL

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Read_Representation
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.cell_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_neg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_smul _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_append _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_cons _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_nil _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Representing profiles by masks

Every profile (nonnegative homogeneous PL function) has a finite mask
representation as in the definition of a finite read. Rather than the
cone-wise Lipschitz argument we use the convex decomposition theory in
`Pressure.PL`, as our definition of PL directly generates by lattice
operations from affine functions.

We also give calculus with the profile mass and mask constructions.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Profile

open MeasureTheory OAI.NumberTheory.Transcendence.Tensor
open scoped Pointwise

/-- Every profile can be implemented by a finite, nonempty mask family. -/
theorem exists_mask (f : Profile) :
    ∃ (ι : Type) (_ : Finite ι) (_ : Nonempty ι) (s : ι → Finset Plane), mask s = f := by
  obtain ⟨t, ht, eq⟩ := f.homog.exists_cell_inf' f.nonneg
  have : Nonempty t := ht.coe_sort
  refine ⟨t, inferInstance, inferInstance, fun K => K.1.vertices, eq_of_forall_le_iff ?_⟩
  intro g
  rw [le_mask]
  simp_rw [span_vertices]
  change (∀ K : t, g.toPL ≤ K.1.support) ↔ g.toPL ≤ f.toPL
  rw [eq]
  simp

end OAI.NumberTheory.ExtendedRiemannHypothesis.Profile
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Birth_Read
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Preservation of read costs

The birth-error condition applies also in the context of a finite read.
Indeed the space of labels with additive shares of an old signal in a
new state is a pullback (all consistent pairs). Thus reading forms
a square.

Subtracting estimates on price increments, we see the read cost
changes at most by the birth error.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Birth

open OAI.NumberTheory.Transcendence.Tensor

variable {S T : State} {ι G K : Type} [Finite ι] [Nonempty ι]
variable [AddCommGroup G] [Finite G] [Field K]

variable (x : S.E → G) (s : ι → Finset Plane)

theorem Square.read (f : Hom S T) :
    Square f (readHom x s) (readHom _ _) (f.read x s) where
  comm _ := rfl
  pair t a h := ⟨⟨t, a.part, a.sum_part.trans (congrArg x h.symm)⟩,
    rfl, Shares.ext h rfl⟩
  rel ht hu :=
    ⟨⟨ht.1, hu.1.2⟩, fun he => Shares.ext (ht.2 he) (hu.1.2.1 he)⟩

variable {x s}

/-- Error in a finite mask cost. -/
theorem Born.mask {f : Hom S T} {ε : ℝ} (h : Born f ε)
    (p : ColdPrice K) (x : S.E → G) (s : ι → Finset Plane) :
    |p.maskCost T.view (x ∘ f) s - p.maskCost S.view x s| ≤ ε := by
  obtain ⟨b, hb⟩ := h.nominal
  obtain ⟨hl, hu⟩ := hb.interval p
  have h' : p.center (T.view.read (x ∘ f) s) - p.center (S.view.read x s)
      ∈ Set.Icc b (b + ε) :=
    hb (Square.read ..) p
  obtain ⟨hl', hu'⟩ := h'
  unfold Price.maskCost
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Reading an old signal has almost the same cost. -/
theorem Born.read [FiniteRead] {f : Hom S T} {ε : ℝ} (h : Born f ε)
    (p : ColdPrice K) (x : S.E → G) (q : Profile) :
    |p.readCost T.view (x ∘ f) q - p.readCost S.view x q| ≤ ε := by
  obtain ⟨_, _, _, s, rfl⟩ := q.exists_mask
  rw [p.readCost_mask, p.readCost_mask]
  exact h.mask p x s

end OAI.NumberTheory.ExtendedRiemannHypothesis.Birth
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Seed_Saturation
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Saturation through births

Preservation of standalone saturation along extensions; used for
seed localization and further upgrades.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Saturation

open Birth NumberField Primes

variable [FiniteRead] {K : Type} [Field K] [NumberField K] {Q : DigitPrime K}
variable {J : ColdPrice (ZMod Q.q)} {C C' n : ℕ}
variable {sa : ScaleParams} {s : Scale Q.q sa} {d : Digit s} {F : Profile}

/-- Standalone saturation pays at most the birth error along an extension. -/
theorem pull {S T : State} {f : Hom S T} {ε : ℝ} {o : Fin n → S.E → 𝓞 K}
    (hf : Born f ε) (h : Saturation Q J C d F S.view o)
    (he : ε + n * (C / d.R) ≤ n * (C' / d.R)) :
    Saturation Q J C' d F T.view (fun i ↦ o i ∘ f) := by
  let x (e : S.E) (i : Fin n) := Q.res (o i e)
  change _ ≤ J.readCost S.view x _ at h
  change _ ≤ J.readCost T.view (x ∘ f) _
  linarith only [h, he, (abs_le.mp (hf.read J x (F.scale d.τ))).1]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Saturation
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Upgrade_Finish
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_neg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_smul _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_append _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_cons _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_nil _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Upgrading seeds in an extended tensor context

Use `Can` to run all the jobs. Nominal pricing ensures an error small enough to maintain
the birth and standalone saturation estimates. With the packet corrections this gives
a full digit jointly satisfying the tag, peel, width and pricing properties.

Here we abstract over the job theorem (one job!) and bit theorem; only their
interfaces matter.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade

open Birth Resonance Primes NumberField OAI.NumberTheory.Transcendence.Tensor

variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K} {sa : ScaleParams}
  {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)} {F : Profile} {C n : ℕ}

variable {s : Scale Q.q sa}

namespace Batch

variable (b : Batch Q s C n)

/-- Construct the corrections in all lanes. -/
lemma can (jobs : JobConclusion K b.p)
    (d : Digit s) (hd : ¬ d.low) :
    Can b.start (n * (1 / d.R)) fun T f (x : T.E → b.bank.W → Fin n → 𝓞 K) =>
      ∀ a j, Correct Q d b.sz.B T.view (b.lows f)
        (b.bank.w a j ∘ b.back f) (fun e => x e a j) := by
  have lane (a : b.bank.W) (j : Fin n) :
      Can b.start (∑ _k : b.bits.Bit, b.p.tol) fun T f =>
        Correct Q d b.sz.B T.view (b.lows f) (b.bank.w a j ∘ b.back f) := by
    have hη : 0 ≤ b.η := mul_nonneg (Nat.cast_nonneg _) Q.c_pos.le
    have hbits := Can.pi fun k => jobs _ b.η hη b.bits.eta_le b.start
      (b.job a j k) (b.held a j k) (b.small a j k)
    exact hbits.map (fun _ => b.combine d) (fun _ => b.correct_q846 d hd a j)
  refine (Can.pi fun a => Can.pi (lane a)).mono ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact b.sz.total_error _ _ d n _ _ b.valid.card_W b.bits.card_le

lemma budget (C : ℕ) (d : Digit s) (n : ℕ) :
    n * (1 / d.R) + n * (C / d.R) ≤ n * (D C / d.R) := by
  rw [← mul_add, ← add_div]
  have := d.R_pos
  gcongr
  exact_mod_cast show 1 + C ≤ D C by unfold D; omega

lemma birth
    (d : Digit s)
    (birth₀ : H.center b.base.view ≤ J.center b.base.view + n * (C / d.R))
    {T : State} {f : Hom b.start T} (hf : Born f (n * (1 / d.R))) :
    H.center T.view + charge (b.lows f) ≤
      J.center (T.view.withLows (b.lows f)) + n * (D C / d.R) := by
  have start : H.center b.start.view + charge (b.lows f) ≤
      J.center (b.start.view.withLows b.bits.low) + n * (C / d.R) := by
    change H.center (b.base.view.prod b.bits.fresh) + charge b.bits.low ≤ _
    rw [b.bits.withLows_eq, H.center_prod, J.center_prod, b.bits.price H J]
    linarith only [birth₀]
  obtain ⟨c, hc⟩ := hf.nominal
  have more :
      c ≤ J.center (T.view.withLows (b.lows f)) -
        J.center (b.start.view.withLows b.bits.low) :=
    (hc.interval_more b.reads J).1
  linarith only [start, more, (hc.interval H).2, budget C d n]

/-- The finite upgrade from a batch, given the job theorem. -/
lemma finish [FiniteRead] (jobs : JobConclusion K b.p)
    (d : Digit s) (hd : ¬ d.low) (hF : ApertureProfile F)
    (height : ∀ i e, WidthLE (b.o i e) ((Real.log d.R) ^ C))
    (birth₀ : H.center b.base.view ≤ J.center b.base.view + n * (C / d.R))
    (sat₀ : Saturation Q J C d F b.base.view b.o) :
    HasDigit Q H J (D C) d F n := by
  obtain ⟨T, f, hf, x, hx⟩ := b.can jobs d hd
  refine ⟨T.E, inferInstance, inferInstance, _, inferInstance, T.view, b.lows f,
    fun i => b.o i ∘ b.back f, ?_⟩
  have base_le : b.base.center.comap (b.back f) ≤ T.center :=
    fun _ _ _ h => ⟨b.base_le f h, fun hs => congrArg (b.back f) (h.2 hs)⟩
  refine merge b.sz d hd hF (fun i e => height i _) _
    (b.valid.pull base_le)
    (fun a j e => x e a j)
    (hx T (.id T))
    (b.bits.lowOK.pull (f := f) (fun _ _ _ h => (f.map h).1))
    (b.birth d birth₀ hf) ?_
  -- Standalone saturation: pass to product and then pull across the job constructions.
  -- The estimate via birth error still works in presence of the low residue copies.
  have sat : Saturation Q J C d F (b.start.view.withLows b.bits.low)
      (fun i => b.o i ∘ Prod.fst) := by
    rw [b.bits.withLows_eq]
    exact le_trans sat₀ (J.readCost_prod_fst b.base.view b.bits.freshPlus _ _).ge
  have := Saturation.pull (f := f.more b.reads) (hf.more b.reads) sat (budget C d n)
  exact this

end Batch

lemma HasDigit.mono {C' : ℕ} {d : Digit s}
    (h : HasDigit Q H J C d F n) (le : C ≤ C') : HasDigit Q H J C' d F n := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hd⟩ := h
  exact ⟨_, inferInstance, inferInstance, _, inferInstance, _, _, _, _, hd.mono le⟩

/-- Except for up to two indices per momentum, there's a high wall. This is how
we feed the bounded-overlap condition to the bit decomposition theorem. -/
lemma walls {E : Type} {bank : SeedBank K n E} {V : View Plane E} {o : Sig n E (𝓞 K)}
    {q m : ℕ} {Z : ℝ}
    (h : bank.ValidAt q m C Z V o) (P : Plane) :
    ∃ t : Finset bank.X, t.card ≤ 2 ∧ ∀ a ∉ t, Z * ‖P‖ ≤ (bank.Ux a).support P := by
  classical
  refine ⟨Finset.univ.filter (fun a => (bank.Ix a).interior P), ?_, ?_⟩
  · simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using h.overlap P
  · exact fun a ha => h.x_wall a P (by simpa using ha)

/-- From high seeds to full digits. -/
theorem digit_q846_oai [FiniteRead] (bits : BitsThm) (jobs : JobThm)
    (hq : 1000000 ≤ Q.q)
    (lo : CanLowDigit Q sa H J) (seeds : CanSeed Q sa H J) :
    HasDigitCircuits Q sa H J := by
  obtain ⟨B₁, bit⟩ := bits K Q
  obtain ⟨B₂, job⟩ := jobs K
  obtain ⟨L, hL⟩ := lo
  obtain ⟨C, hC⟩ := seeds
  refine ⟨max L (D C), ?_⟩
  filter_upwards [hL, hC, eventually_size_q846 Q hq sa C (max B₁ B₂)]
    with s lows highs sz0
  obtain ⟨sz, large⟩ := sz0
  obtain ⟨lb₁, lb₂⟩ := max_le_iff.mp large
  intro d F hF
  change ∀ᶠ n in Filter.atTop, HasDigit Q H J (max L (D C)) d F n
  by_cases hd : d.low
  · exact (lows d F hd hF).mono fun _ h => HasDigit.mono h (le_max_left _ _)
  refine (highs d hd F hF).mono fun n seed => HasDigit.mono ?_ (le_max_right _ _)
  obtain ⟨E, _, _, V, o, seed⟩ := seed
  obtain ⟨bank, valid⟩ := seed.bank
  -- Choose clock parameters, instantiate the bit theorem.
  let p := sz.params valid.M_lower valid.M_upper
  have small : p.B ^ 500 ≤ s.b := by
    rw [show p.B = sz.B from rfl]
    exact sz.B_small
  obtain ⟨bits⟩ := bit p lb₁ rfl C s.b small s.b_le_m valid.M_upper
    E V n bank.X valid.card_X bank.x bank.Ux
    (fun a j e => (valid.width_x a j e).mono sz.width_le)
    valid.holds_x (walls valid)
  let b : Batch Q s C n := ⟨sz, State.mk E V, bank, o, valid, bits⟩
  exact b.finish (job p lb₂) d hd hF seed.height seed.birth seed.standalone

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade
end

theorem solution : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.digit_q846_oai := @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.digit_q846_oai
