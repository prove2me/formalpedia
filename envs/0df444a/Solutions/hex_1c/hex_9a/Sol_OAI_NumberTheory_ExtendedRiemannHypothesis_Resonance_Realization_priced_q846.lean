-- Prove2me | solution 1 for OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Realization.priced_q846
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T16:23:09.44228+00:00
-- url     : https://prove2.me/submissions/e6d449f6-fbbf-4f8b-8c4b-66863702b3cb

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
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Order.WithTop
import Definitions.hex_20.hex_e2.Def_OAIQ846ER022
import Definitions.hex_9b.hex_67.Def_OAIQ846ER030
import Definitions.hex_1b.hex_1e.Def_OAIQ846ER035

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Angular_Defs
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Angular_Basic
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Angular_Polar
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Angular_Gaussian
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

lemma m_pos : 0 < s.m := s.b_pos.trans_le s.b_le_m

end Scale

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Comparison_DigitIndex
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

lemma one_le_r : 1 ≤ d.r := by
  have hm : (1 : ℝ) ≤ s.m := by exact_mod_cast s.m_pos
  exact (le_add_of_nonneg_right (Real.log_nonneg hm)).trans d.r_lower

lemma r_pos : 0 < d.r := zero_lt_one.trans_le d.one_le_r

lemma one_le_R : 1 ≤ d.R := one_le_pow₀ d.one_le_r

lemma R_pos : 0 < d.R := zero_lt_one.trans_le d.one_le_R

lemma τ_pos : 0 < d.τ := inv_pos.mpr (pow_pos d.r_pos _)

lemma τ_le_one : d.τ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ d.one_le_r)

lemma τ_sq : d.τ ^ 2 = d.R⁻¹ := by
  rw [τ, inv_pow, ← pow_mul, R]

end Digit
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_View_Basic
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.instFiniteSpace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View

/-! ## Support -/

variable {S S' X Y : Type} {A : Type*}

theorem supp_copies (t : Finset S) (f : X → A) :
    (copies t f).supp ⊆ t := by
  rintro s ⟨x, y, hn⟩
  exact (Classical.not_imp.mp hn).1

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
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instT2Space _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instTopologicalSpace _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_View_Sum
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instT2Space _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Copy.lot_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Folding and shared labels on views
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price

open View

variable {S K X I : Type} [Field K] {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}
    [Finite X] [Fintype I] (p : Price W v) {V : View S X} {s : Finset S}

/-- Price of a shared label, written as a view. -/
theorem cost_copies (hs : s.Nonempty) (X : Type) [Finite X] [Nonempty X] :
    p.cost (copies s (id : X → X)) 1 = ↑(W s * Real.log (Nat.card X)) := by
  classical
  let := Fintype.ofFinite X
  let V := copies s (id : X → X)
  have e : V.expand 1 = ∑ x, fun y => if y = V.encode x then 1 else (0 : K) := by
    funext y
    simp [expand, push_apply, eq_comm]
  change p.cost V 1 = _
  rw [cost, e, p.val_label_soft hs, soft_const, zero_add, Nat.card_eq_fintype_card]
  · rw [supp_layout]
    exact supp_copies ..
  · intro a ha i j h
    exact (V.rel_layout_encode a i j).mp h ha

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Label_CenteredPrice
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

lemma center_isEmpty [IsEmpty E] (V : View S E) : p.center V = 0 := by
  rw [center, show (1 : E → K) = 0 from Subsingleton.elim .., cost_zero, WithBot.unbotD_bot]

lemma center_prod [Nonempty E] [Nonempty F] (V : View S E) (W : View S F) :
    p.center (V.prod W) = p.center V + p.center W := by
  rw [← WithBot.coe_eq_coe, WithBot.coe_add,
    coe_center, coe_center, coe_center, View.center_prod, cost_prod_one]

variable [DecidableEq S]

lemma center_copies (E : Type) [Finite E] (s : Finset S) :
    p.center (View.copies s (id : E → E)) = w (insert 0 s) * Real.log (Nat.card E) := by
  cases isEmpty_or_nonempty E
  · simp [center_isEmpty]
  have e : (View.copies s (id : E → E)).center = View.copies (insert 0 s) id := by
    ext; simp only [View.rel_center, View.rel_copies, id_eq,
      Finset.mem_insert, or_imp]; exact and_comm
  rw [← WithBot.coe_eq_coe, coe_center, e, cost_copies p (Finset.insert_nonempty ..)]

end Price
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_Geometry_Base
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

lemma hull_eq_sup (s : Finset Plane) : hull s = s.sup seg :=
  eq_of_forall_ge_iff fun _ => by simp [hull_le]

@[simp] lemma hull_insert (x : Plane) (s : Finset Plane) : hull (insert x s) = seg x ⊔ hull s := by
  rw [hull_eq_sup, Finset.sup_insert, hull_eq_sup]

@[simp] lemma hull_empty : hull ∅ = 0 := by simp [hull_eq_sup]

@[simp] lemma seg_zero : seg 0 = 0 := le_antisymm (by simp) (Cell.zero_le _)

/-! ### Minkowski sum and dilation -/

end Cell

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_Geometry_Cell
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Supports and widths

`K.support` bundles the support function of a cell as a piecewise linear function.
Dual identity for intersections (inf-convolution) comes later.

`K.width` is defined from the Gaussian width of its vertices; in a later
module we express it via angular integration against half arc length.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
namespace Cell

open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace Classical

variable (K L : Cell)

/-- To compute support one can maximize on any generating set, not just vertices. -/
lemma support_of_convexHull (s : Finset Plane) (hs : s.Nonempty)
    (h : convexHull ℝ (s : Set Plane) = K) (P : Plane) :
    K.support P = s.sup' hs (fun x => ⟪x, P⟫) := by
  apply le_antisymm
  · rw [support_le]
    change (K : Set Plane) ⊆ {x | ⟪x, P⟫ ≤ _}
    rw [← h]
    exact convexHull_min (fun _ hx => Finset.le_sup' (fun x => ⟪x, P⟫) hx) (convex_half ..)
  · rw [Finset.sup'_le_iff]
    exact fun x hx => K.inner_le_support (show x ∈ (K : Set Plane) from
      h ▸ subset_convexHull _ _ hx) P

end Cell
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_Geometry_Width
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_toPL _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.cell_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_neg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_smul _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_append _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_cons _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_nil _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Width of cells

Express the Gaussian width as the angular integral of support.
It is thus intrinsic, independent of the finite generating set,
and inherits support's positivity, additivity, and homogeneity.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
namespace Cell

open OAI.NumberTheory.Transcendence.Tensor MeasureTheory Filter
open scoped Real Classical RealInnerProductSpace

variable (K L : Cell)

/-- Angular formula with angular measure normalized as half arc length. -/
lemma width_eq_angular : K.width = ∫ P, K.support P ∂angular := by
  rw [width, OAI.NumberTheory.ExtendedRiemannHypothesis.width_eq_angular K.vertices_nonempty]
  simp_rw [support_eq]

/-- Gaussian width is independent of finite generating set. -/
lemma width_of_convexHull (s : Finset Plane) (h : convexHull ℝ (s : Set Plane) = K) :
    K.width = Flat.width s := by
  have hs : s.Nonempty := by
    rw [← Finset.coe_nonempty, ← convexHull_nonempty_iff (𝕜 := ℝ), h]
    exact K.nonempty
  rw [width_eq_angular, OAI.NumberTheory.ExtendedRiemannHypothesis.width_eq_angular hs]
  simp_rw [support_of_convexHull _ s hs h]

lemma width_hull (s : Finset Plane) : (hull s).width = Flat.width (insert 0 s) :=
  width_of_convexHull _ _ (by rw [coe_hull, Finset.coe_insert])

@[simp] lemma width_zero : width 0 = 0 := by simp [width_eq_angular]

end Cell
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Primes_Digit_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

lemma q_pos : 0 < P.q := P.prime_q.pos

/-! ### Exact division by generator powers -/

end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Read_Mask
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.width_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.cell_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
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

@[simp] theorem span_empty : span ∅ = 0 := by simp [span]

@[simp] theorem span_vertices (K : Cell) : span K.vertices = K.profile := by simp [span]

end Profile

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Birth_Square
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

namespace Square

variable {f : Hom S T} {g : Hom S U} {h : Hom T V} {i : Hom U V}
variable {T' V' : State}

theorem flip (hs : Square f g h i) : Square g f i h where
  comm x := (hs.comm x).symm
  pair y x hyx := by
    obtain ⟨z, hz, hz'⟩ := hs.pair x y hyx.symm
    exact ⟨z, hz', hz⟩
  rel := fun h₁ h₂ => hs.rel h₂ h₁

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

end Square

variable {f : Hom S T}

theorem Nominal.interval (h : Nominal f b ε) {K : Type} [Field K] (p : ColdPrice K) :
    p.center T.view - p.center S.view ∈ Set.Icc b (b + ε) :=
  h (.id f) p

variable {g : Hom S U} {h : Hom T V} {i : Hom U V}

theorem Nominal.push (hb : Nominal f b ε) (sq : Square f g h i) : Nominal i b ε := by
  intro _ _ _ _ _ sq'
  exact hb (sq.flip.paste sq'.flip).flip

end OAI.NumberTheory.ExtendedRiemannHypothesis.Birth
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Birth_Ops
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

theorem Nominal.interval_more {f : Hom S T} (h : Nominal f b ε) (V : View Plane S.E)
    {K : Type} [Field K] (p : ColdPrice K) :
    p.center (T.view ⊔ V.comap f) - p.center (S.view ⊔ V) ∈ Set.Icc b (b + ε) :=
  (h.more V).interval p

/-! ### Fresh labels -/

end OAI.NumberTheory.ExtendedRiemannHypothesis.Birth
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Params
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instFintypeBin _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instInhabitedBin _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Internal scales of a pulse

`Params q` matches "Parameters" (t:params). To keep circuit statements
small it contains just the powering exponent `k` (also the last stage)
and a single large parameter `B` in terms of which all geometric scales
are expressed; both depend on the digit position. The prime `q` is
fixed in asymptotics and not assumed prime here.

Geometry and exact pulse identities use just this finite setup.
When we build pulses for a whole family of digits we choose these
parameters and also use that `B` is sufficiently large.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

namespace Params

variable {q : ℕ} (p : Params q)

theorem W_pos : 0 < p.W := pow_pos p.B_pos _

end Params
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Geometry_Defs
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.span_empty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.Window.trims_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.mem_retained _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Holding geometry of a pulse

Common geometry for the pulse circuit syntax, construction, propagation,
and tangent calculation. See "The circuit" in t:unary.

Some cells are also needed as explicit configurations of sites:
`K0sites` for comparison in the mirror bound, `Kin` for input labels, and
`S` for the controller.
-/

section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
namespace Params

open scoped Classical

variable {q : ℕ} (p : Params q)

/-! ### Elementary inclusions -/

theorem zero_mem_Ssites : 0 ∈ p.Ssites := by simp [Ssites, common]

end Params

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Sig
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

theorem sigMap_scramble (f : R →+* S) (x : Sig n E R) :
    sigMap f (scramble π x) = scramble π (sigMap f x) := rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_CircuitMap
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.instFiniteSpace _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.Window.trims_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.center_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.comap_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copies_empty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copies_le_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copy_const _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copy_le_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.join_le_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.map_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_bot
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

theorem Branch.map_out (g : Branch p n E R) (d : ℕ) :
    (g.map φ).out d = sigMap φ (g.out d) := by
  simp [out, map]

theorem Fork.map_raw (f : Fork p n E R) (ctrl) (d : ℕ) :
    (f.map φ).raw ctrl d = sigMap φ (f.raw ctrl d) := by
  simp [raw, map, Branch.map_out, sigMap_scramble]

include hv

theorem Branch.Valid.map {g : Branch p n E R} {W U X Y} (hg : g.Valid V W U X Y) :
    (g.map φ).Valid V' W U (sigMap φ X) (sigMap φ Y) where
  sum_x := by rw [← hg.sum_x, map_sum]; rfl
  sum_y := by rw [← hg.sum_y, map_sum]; rfl
  sum_w i j := by
    change (∑ l, sigMap φ (g.w i j l)) = sigMap φ (g.x i) * sigMap φ (g.y j)
    rw [← map_sum, hg.sum_w, map_mul]
  held_x i := ((hg.held_x i).sigMap φ).mono_view hv
  held_y j := ((hg.held_y j).sigMap φ).mono_view hv
  held_w i j l := ((hg.held_w i j l).sigMap φ).mono_view hv

variable {s : Setup p V n R} {f : Fork p n E R} {x u a v : Sig n E R}

theorem Fork.Valid.map (hf : f.Valid s a v) :
    (f.map φ).Valid (s.map φ hv) (sigMap φ a) (sigMap φ v) :=
  ⟨hf.fst.map φ hv, hf.snd.map φ hv⟩

theorem Gap.map (sp : Gap p V x u a) :
    Gap p V' (sigMap φ x) (sigMap φ u) (sigMap φ a) where
  add_eq := by rw [← sp.add_eq, map_add]
  held_up := (sp.held_up.sigMap φ).mono_view hv
  held_down := (sp.held_down.sigMap φ).mono_view hv

theorem Run.map {d : ℕ} (hr : Run s u a d v) :
    Run (s.map φ hv) (sigMap φ u) (sigMap φ a) d (sigMap φ v) := by
  induction hr with
  | start sp => exact .start (sp.map φ hv)
  | @step d v v' a' f _ hf sp ih =>
    refine .step (a' := sigMap φ a') ih (hf.map φ hv) ?_
    rw [Fork.map_raw]
    exact sp.map φ hv

theorem Fork.Final.map (hf : f.Final s) : (f.map φ).Final (s.map φ hv) := by
  obtain ⟨_, _, _, hr, hf⟩ := hf
  exact ⟨_, _, _, hr.map φ hv, hf.map φ hv⟩

/-- Applying a ring map to a pulse. -/
theorem Pulse.map {o : Sig n E R} (ho : Pulse s o) :
    Pulse (s.map φ hv) (sigMap φ o) := by
  obtain ⟨f, hf, rfl⟩ := ho
  exact ⟨_, hf.map φ hv, f.map_raw φ _ _⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Geometry_Mirror
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.span_empty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.Window.trims_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.mem_retained _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Mirror sites in the pulse
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params

open scoped Classical
open Reflection.Mirror

private theorem ec14636_1774_1_4 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B_ge q p

private theorem ec14636_1774_1_11 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec14636_1774_1_5 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec14636_1774_1_5 q p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec14636_1774_1_5 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec14636_1774_1_5 q p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec14636_1774_1_5 q p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec14636_1774_1_5 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec14636_1774_1_5 q p) → @LE.le Real Real.instLE (ec14636_1774_1_5 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec14636_1774_1_5 q p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec14636_1774_1_5 q p)

private theorem ec14636_1774_1_35 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec14636_1774_1_5 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec14636_1774_1_5 q p) ec14636_1774_1_12)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec14636_1774_1_5 q p) ec14636_1774_1_12)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec14636_1774_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec14636_1774_1_5 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec14636_1774_1_5 q p) → @LE.le Real Real.instLE (ec14636_1774_1_5 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec14636_1774_1_5 q p) ec14636_1774_1_12) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec14636_1774_1_11 q p ec14636_1774_1_12 (@Eq.refl Bool Bool.true)).2

private theorem ec14636_1774_1_59 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec14636_1774_1_41 ec14636_1774_1_16) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec14636_1774_1_16) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec14636_1774_1_16) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec14636_1774_1_41 ec14636_1774_1_16 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

private theorem ec14636_1774_1_88 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec14636_1774_1_17 ec14636_1774_1_84 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec14636_1774_1_17 ec14636_1774_1_84) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec14636_1774_1_17 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40004) ec14636_1774_1_17 ec14636_1774_1_84

private theorem ec14636_1774_1_89 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec14636_1774_1_17 ec14636_1774_1_84 ec14636_1774_1_17 ec14636_1774_1_84 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40004) ec14636_1774_1_17 ec14636_1774_1_84

private theorem ec14636_1774_1_90 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec14636_1774_1_17 ec14636_1774_1_84 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec14636_1774_1_17 ec14636_1774_1_84) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec14636_1774_1_17 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40004) ec14636_1774_1_17 ec14636_1774_1_84

private theorem ec14636_1774_1_118 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec14636_1774_1_17 ec14636_1774_1_84 ec14636_1774_1_6 ec14636_1774_1_31 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40004) ec14636_1774_1_17 ec14636_1774_1_84 ec14636_1774_1_6 ec14636_1774_1_72 ec14636_1774_1_31 ec14636_1774_1_89

private theorem ec14636_1774_1_124 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7259824) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7259824) ec14636_1774_1_45 (ec14636_1774_1_123 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7259824) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7259824) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7259824) ec14636_1774_1_45 (ec14636_1774_1_123 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec14636_1774_1_45 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 7259824) ec14636_1774_1_45 (ec14636_1774_1_123 q p)

private theorem ec14636_1774_1_126 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7259824) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7259824) ec14636_1774_1_45 (ec14636_1774_1_123 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7259824) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7259824) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7259824) ec14636_1774_1_45 (ec14636_1774_1_123 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 7259824) ec14636_1774_1_45 (ec14636_1774_1_123 q p)

private theorem ec14636_1774_1_127 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7259824) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7259824) ec14636_1774_1_45 (ec14636_1774_1_123 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7259824) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7259824) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7259824) ec14636_1774_1_45 (ec14636_1774_1_123 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec14636_1774_1_45 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 7259824) ec14636_1774_1_45 (ec14636_1774_1_123 q p)

private theorem ec14636_1774_1_128 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7259824) ec14636_1774_1_45 (ec14636_1774_1_123 q p) ec14636_1774_1_45 (ec14636_1774_1_123 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 7259824) ec14636_1774_1_45 (ec14636_1774_1_123 q p)

private theorem ec14636_1774_1_129 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec14636_1774_1_125 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec14636_1774_1_125 q p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec14636_1774_1_125 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec14636_1774_1_125 q p)

private theorem ec14636_1774_1_130 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec14636_1774_1_125 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec14636_1774_1_125 q p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec14636_1774_1_125 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec14636_1774_1_125 q p)

private theorem ec14636_1774_1_131 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec14636_1774_1_125 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec14636_1774_1_125 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec14636_1774_1_125 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec14636_1774_1_125 q p)

private theorem ec14636_1774_1_132 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec14636_1774_1_125 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec14636_1774_1_125 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec14636_1774_1_125 q p)

private theorem ec14636_1774_1_133 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec14636_1774_1_125 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec14636_1774_1_125 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec14636_1774_1_125 q p)

private theorem ec14636_1774_1_134 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec14636_1774_1_125 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec14636_1774_1_125 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec14636_1774_1_125 q p)

private theorem ec14636_1774_1_135 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec14636_1774_1_125 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec14636_1774_1_125 q p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec14636_1774_1_125 q p) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec14636_1774_1_125 q p)

private theorem ec14636_1774_1_138 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7259824) ec14636_1774_1_45 (ec14636_1774_1_123 q p) ec14636_1774_1_40 (ec14636_1774_1_119 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec14636_1774_1_126 q p ec14636_1774_1_40 ec14636_1774_1_75 (ec14636_1774_1_119 q p) (ec14636_1774_1_128 q p)

private theorem ec14636_1774_1_139 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7259824) ec14636_1774_1_45 (ec14636_1774_1_123 q p) ec14636_1774_1_38 (ec14636_1774_1_115 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec14636_1774_1_126 q p ec14636_1774_1_38 (ec14636_1774_1_49 q p) (ec14636_1774_1_115 q p) (ec14636_1774_1_138 q p)

private theorem ec14636_1774_1_140 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec14636_1774_1_72 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40004) ec14636_1774_1_17 ec14636_1774_1_84 (Nat.add ec14636_1774_1_32 ec14636_1774_1_39) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec14636_1774_1_72 (nat_lit 0) (ec14636_1774_1_18 ec14636_1774_1_6) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec14636_1774_1_87) (ec14636_1774_1_90 ec14636_1774_1_6 ec14636_1774_1_72 ec14636_1774_1_31 ec14636_1774_1_89) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec14636_1774_1_87 ec14636_1774_1_32 ec14636_1774_1_39 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec14636_1774_1_87 ec14636_1774_1_25 Bool.true (nat_lit 9999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec14636_1774_1_87 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec14636_1774_1_20 (nat_lit 0) ec14636_1774_1_22 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec14636_1774_1_87) (ec14636_1774_1_88 (nat_lit 1) ec14636_1774_1_20 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec14636_1774_1_118) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec14636_1774_1_87 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) ec14636_1774_1_20) ec14636_1774_1_72 ec14636_1774_1_28 ec14636_1774_1_26 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec14636_1774_1_87 ec14636_1774_1_20 ec14636_1774_1_23 (nat_lit 10000) (ec14636_1774_1_90 (nat_lit 1) ec14636_1774_1_20 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec14636_1774_1_118)) (ec14636_1774_1_88 ec14636_1774_1_6 ec14636_1774_1_72 ec14636_1774_1_31 ec14636_1774_1_89) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec14636_1774_1_72 ec14636_1774_1_20 Bool.false (nat_lit 10000) (nat_lit 0) ec14636_1774_1_59)))

private theorem ec14636_1774_1_141 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7259824) ec14636_1774_1_45 (ec14636_1774_1_123 q p)) (ec14636_1774_1_14 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec14636_1774_1_45 ec14636_1774_1_37) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec14636_1774_1_127 q p ec14636_1774_1_37 (ec14636_1774_1_14 q p) (ec14636_1774_1_113 q p) (ec14636_1774_1_139 q p)

private theorem ec14636_1774_1_142 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7259824) ec14636_1774_1_45 (ec14636_1774_1_123 q p) ec14636_1774_1_37 (ec14636_1774_1_113 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec14636_1774_1_126 q p ec14636_1774_1_37 (ec14636_1774_1_14 q p) (ec14636_1774_1_113 q p) (ec14636_1774_1_139 q p)

private theorem ec14636_1774_1_143 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7259824) ec14636_1774_1_45 (ec14636_1774_1_123 q p) ec14636_1774_1_34 ec14636_1774_1_111 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec14636_1774_1_126 q p ec14636_1774_1_34 (ec14636_1774_1_47 q p) ec14636_1774_1_111 (ec14636_1774_1_142 q p)

private theorem ec14636_1774_1_144 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7259824) ec14636_1774_1_45 (ec14636_1774_1_123 q p) ec14636_1774_1_29 ec14636_1774_1_102 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec14636_1774_1_126 q p ec14636_1774_1_29 ec14636_1774_1_7 ec14636_1774_1_102 (ec14636_1774_1_143 q p)

private theorem ec14636_1774_1_145 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7259824) ec14636_1774_1_45 (ec14636_1774_1_123 q p) ec14636_1774_1_27 ec14636_1774_1_92 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec14636_1774_1_126 q p ec14636_1774_1_27 ec14636_1774_1_9 ec14636_1774_1_92 (ec14636_1774_1_144 q p)

private theorem ec14636_1774_1_146 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7259824) ec14636_1774_1_45 (ec14636_1774_1_123 q p) ec14636_1774_1_24 ec14636_1774_1_82 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec14636_1774_1_126 q p ec14636_1774_1_24 ec14636_1774_1_10 ec14636_1774_1_82 (ec14636_1774_1_145 q p)

private theorem ec14636_1774_1_147 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7259824) ec14636_1774_1_45 (ec14636_1774_1_123 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec14636_1774_1_46) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec14636_1774_1_45 ec14636_1774_1_13) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec14636_1774_1_124 q p ec14636_1774_1_13 ec14636_1774_1_46 ec14636_1774_1_43 (ec14636_1774_1_146 q p)

private theorem ec14636_1774_1_148 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7259824) ec14636_1774_1_45 (ec14636_1774_1_123 q p) ec14636_1774_1_13 ec14636_1774_1_43 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec14636_1774_1_126 q p ec14636_1774_1_13 ec14636_1774_1_46 ec14636_1774_1_43 (ec14636_1774_1_146 q p)

private theorem ec14636_1774_1_149 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7259824) ec14636_1774_1_45 (ec14636_1774_1_123 q p) ec14636_1774_1_0 ec14636_1774_1_30 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec14636_1774_1_126 q p ec14636_1774_1_0 ec14636_1774_1_8 ec14636_1774_1_30 (ec14636_1774_1_148 q p)

private theorem ec14636_1774_1_150 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec14636_1774_1_8 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec14636_1774_1_19 ec14636_1774_1_9) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec14636_1774_1_125 q p) (Nat.add ec14636_1774_1_93 ec14636_1774_1_54) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec14636_1774_1_129 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec14636_1774_1_19 ec14636_1774_1_9) ec14636_1774_1_8 ec14636_1774_1_93 ec14636_1774_1_54 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec14636_1774_1_125 q p) ec14636_1774_1_19 ec14636_1774_1_9 ec14636_1774_1_64 ec14636_1774_1_65 (ec14636_1774_1_133 q p ec14636_1774_1_10 ec14636_1774_1_62 (nat_lit 4) (ec14636_1774_1_124 q p ec14636_1774_1_24 ec14636_1774_1_10 ec14636_1774_1_82 (ec14636_1774_1_145 q p))) (ec14636_1774_1_124 q p ec14636_1774_1_27 ec14636_1774_1_9 ec14636_1774_1_92 (ec14636_1774_1_144 q p))) (ec14636_1774_1_127 q p ec14636_1774_1_0 ec14636_1774_1_8 ec14636_1774_1_30 (ec14636_1774_1_148 q p))

private theorem ec14636_1774_1_151 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec14636_1774_1_125 q p) (Nat.add ec14636_1774_1_93 ec14636_1774_1_54) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec14636_1774_1_150 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10000) (nat_lit 4) (nat_lit 2) (nat_lit 625) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true))

private theorem ec14636_1774_1_152 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec14636_1774_1_125 q p) (Nat.mul (Nat.succ (nat_lit 47039)) ec14636_1774_1_109) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec14636_1774_1_132 q p ec14636_1774_1_109 Bool.false (nat_lit 47039) (ec14636_1774_1_151 q p)

private theorem ec14636_1774_1_153 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec14636_1774_1_125 q p) ec14636_1774_1_91 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec14636_1774_1_125 q p) (Nat.add ec14636_1774_1_110 ec14636_1774_1_91) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec14636_1774_1_131 q p ec14636_1774_1_110 ec14636_1774_1_91 Bool.false Bool.false (ec14636_1774_1_152 q p)

private theorem ec14636_1774_1_154 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec14636_1774_1_125 q p) (Nat.add ec14636_1774_1_97 ec14636_1774_1_107) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec14636_1774_1_131 q p ec14636_1774_1_97 ec14636_1774_1_107 Bool.false Bool.false (ec14636_1774_1_132 q p ec14636_1774_1_94 Bool.false (nat_lit 734) (ec14636_1774_1_130 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec14636_1774_1_46) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec14636_1774_1_7) ec14636_1774_1_60 ec14636_1774_1_69 (ec14636_1774_1_133 q p ec14636_1774_1_46 ec14636_1774_1_57 (nat_lit 594) (ec14636_1774_1_147 q p)) (ec14636_1774_1_134 q p ec14636_1774_1_7 ec14636_1774_1_66 (nat_lit 256) (ec14636_1774_1_127 q p ec14636_1774_1_29 ec14636_1774_1_7 ec14636_1774_1_102 (ec14636_1774_1_143 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)).1)) (ec14636_1774_1_132 q p ec14636_1774_1_106 Bool.false (nat_lit 47039) (ec14636_1774_1_130 q p ec14636_1774_1_75 (ec14636_1774_1_14 q p) ec14636_1774_1_80 ec14636_1774_1_73 (ec14636_1774_1_124 q p ec14636_1774_1_40 ec14636_1774_1_75 (ec14636_1774_1_119 q p) (ec14636_1774_1_128 q p)) (ec14636_1774_1_141 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec14636_1774_1_72 (ec14636_1774_1_5 q p) (ec14636_1774_1_4 q p) ec14636_1774_1_140)))

private theorem ec14636_1774_1_155 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec14636_1774_1_125 q p) (Nat.add ec14636_1774_1_85 ec14636_1774_1_117) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec14636_1774_1_131 q p ec14636_1774_1_85 ec14636_1774_1_117 Bool.false Bool.false (ec14636_1774_1_132 q p ec14636_1774_1_83 Bool.false (nat_lit 624749) (ec14636_1774_1_129 q p ec14636_1774_1_20 ec14636_1774_1_46 ec14636_1774_1_52 ec14636_1774_1_56 (ec14636_1774_1_124 q p (nat_lit 1) ec14636_1774_1_20 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7259824)) (ec14636_1774_1_149 q p)) (ec14636_1774_1_127 q p ec14636_1774_1_13 ec14636_1774_1_46 ec14636_1774_1_43 (ec14636_1774_1_146 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec14636_1774_1_46 ec14636_1774_1_20 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo))) (ec14636_1774_1_131 q p ec14636_1774_1_103 ec14636_1774_1_108 Bool.false Bool.false (ec14636_1774_1_132 q p ec14636_1774_1_100 Bool.false (nat_lit 7) (ec14636_1774_1_129 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6000) (ec14636_1774_1_14 q p)) (ec14636_1774_1_47 q p) ec14636_1774_1_78 ec14636_1774_1_70 (ec14636_1774_1_133 q p (ec14636_1774_1_14 q p) ec14636_1774_1_74 (nat_lit 6000) (ec14636_1774_1_124 q p ec14636_1774_1_37 (ec14636_1774_1_14 q p) (ec14636_1774_1_113 q p) (ec14636_1774_1_139 q p))) (ec14636_1774_1_127 q p ec14636_1774_1_34 (ec14636_1774_1_47 q p) ec14636_1774_1_111 (ec14636_1774_1_142 q p)) (ec14636_1774_1_35 q p).2.1)) (ec14636_1774_1_132 q p ec14636_1774_1_105 Bool.false (nat_lit 7) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec14636_1774_1_125 q p) (ec14636_1774_1_49 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 120) (ec14636_1774_1_14 q p)) ec14636_1774_1_79 ec14636_1774_1_77 (ec14636_1774_1_124 q p ec14636_1774_1_38 (ec14636_1774_1_49 q p) (ec14636_1774_1_115 q p) (ec14636_1774_1_138 q p)) (ec14636_1774_1_134 q p (ec14636_1774_1_14 q p) ec14636_1774_1_73 (nat_lit 120) (ec14636_1774_1_141 q p)) (ec14636_1774_1_11 q p ec14636_1774_1_15 (@Eq.refl Bool Bool.true)).2.2.1)))

private theorem ec14636_1774_1_156 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec14636_1774_1_125 q p) (Nat.add ec14636_1774_1_110 ec14636_1774_1_91) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec14636_1774_1_153 q p (ec14636_1774_1_132 q p ec14636_1774_1_86 Bool.false (nat_lit 188159) (ec14636_1774_1_129 q p ec14636_1774_1_46 ec14636_1774_1_10 ec14636_1774_1_57 ec14636_1774_1_61 (ec14636_1774_1_147 q p) (ec14636_1774_1_127 q p ec14636_1774_1_24 ec14636_1774_1_10 ec14636_1774_1_82 (ec14636_1774_1_145 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)))

private theorem ec14636_1774_1_157 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec14636_1774_1_125 q p) (Nat.add ec14636_1774_1_98 ec14636_1774_1_114) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec14636_1774_1_131 q p ec14636_1774_1_98 ec14636_1774_1_114 Bool.false Bool.false (ec14636_1774_1_132 q p ec14636_1774_1_95 Bool.false (nat_lit 47039) (ec14636_1774_1_129 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec14636_1774_1_7) ec14636_1774_1_9 ec14636_1774_1_68 ec14636_1774_1_63 (ec14636_1774_1_133 q p ec14636_1774_1_7 ec14636_1774_1_67 (nat_lit 4) (ec14636_1774_1_124 q p ec14636_1774_1_29 ec14636_1774_1_7 ec14636_1774_1_102 (ec14636_1774_1_143 q p))) (ec14636_1774_1_127 q p ec14636_1774_1_27 ec14636_1774_1_9 ec14636_1774_1_92 (ec14636_1774_1_144 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 625) (nat_lit 4) (nat_lit 5) (@Eq.refl Bool Bool.true)))) (ec14636_1774_1_154 q p)

private theorem ec14636_1774_1_158 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec14636_1774_1_125 q p) (Nat.add ec14636_1774_1_99 ec14636_1774_1_116) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec14636_1774_1_131 q p ec14636_1774_1_99 ec14636_1774_1_116 Bool.false Bool.false (ec14636_1774_1_132 q p ec14636_1774_1_96 Bool.false (nat_lit 47039) (ec14636_1774_1_129 q p ec14636_1774_1_8 ec14636_1774_1_75 ec14636_1774_1_53 ec14636_1774_1_81 (ec14636_1774_1_124 q p ec14636_1774_1_0 ec14636_1774_1_8 ec14636_1774_1_30 (ec14636_1774_1_148 q p)) (ec14636_1774_1_127 q p ec14636_1774_1_40 ec14636_1774_1_75 (ec14636_1774_1_119 q p) (ec14636_1774_1_128 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec14636_1774_1_72 Bool.false (nat_lit 10000) (nat_lit 1) ec14636_1774_1_59))) (ec14636_1774_1_156 q p)

private theorem ec14636_1774_1_159 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec14636_1774_1_125 q p) ec14636_1774_1_121 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec14636_1774_1_125 q p) (Nat.add ec14636_1774_1_122 ec14636_1774_1_121) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec14636_1774_1_131 q p ec14636_1774_1_122 ec14636_1774_1_121 Bool.false Bool.false (ec14636_1774_1_158 q p)

private theorem ec14636_1774_1_160 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec14636_1774_1_125 q p) (Nat.add ec14636_1774_1_122 ec14636_1774_1_121) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec14636_1774_1_159 q p (ec14636_1774_1_157 q p)

private theorem ec14636_1774_1_161 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec14636_1774_1_125 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec14636_1774_1_125 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec14636_1774_1_125 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec14636_1774_1_131 q p

private theorem ec14636_1774_1_163 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec14636_1774_1_125 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec14636_1774_1_125 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec14636_1774_1_132 q p

private theorem ec14636_1774_1_165 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec14636_1774_1_125 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec14636_1774_1_125 q p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec14636_1774_1_125 q p) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec14636_1774_1_135 q p

private theorem ec14636_1774_1_166 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7259824) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7259824) ec14636_1774_1_45 (ec14636_1774_1_123 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7259824) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7259824) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7259824) ec14636_1774_1_45 (ec14636_1774_1_123 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec14636_1774_1_45 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec14636_1774_1_127 q p

private theorem ec14636_1774_1_169 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), Not (@LE.le Real Real.instLE (ec14636_1774_1_42 q p) (ec14636_1774_1_44 q p)) → False :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Not (@LE.le Real Real.instLE (ec14636_1774_1_42 q p) (ec14636_1774_1_44 q p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 7259824) ec14636_1774_1_45 (ec14636_1774_1_123 q p) (Nat.add ec14636_1774_1_136 ec14636_1774_1_137) (ec14636_1774_1_161 q p ec14636_1774_1_136 ec14636_1774_1_137 Bool.true Bool.false (ec14636_1774_1_161 q p ec14636_1774_1_112 ec14636_1774_1_120 Bool.true Bool.false (ec14636_1774_1_161 q p ec14636_1774_1_104 ec14636_1774_1_58 Bool.true Bool.true (ec14636_1774_1_163 q p ec14636_1774_1_101 Bool.true (nat_lit 7) (ec14636_1774_1_165 q p (ec14636_1774_1_164 q p) (ec14636_1774_1_162 q p) ec14636_1774_1_71 ec14636_1774_1_76 (ec14636_1774_1_124 q p ec14636_1774_1_34 (ec14636_1774_1_164 q p) ec14636_1774_1_111 (ec14636_1774_1_142 q p)) (ec14636_1774_1_166 q p ec14636_1774_1_38 (ec14636_1774_1_162 q p) (ec14636_1774_1_115 q p) (ec14636_1774_1_138 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec14636_1774_1_168 q p) (ec14636_1774_1_167 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec14636_1774_1_167 q p) (ec14636_1774_1_168 q p) h) ((ec14636_1774_1_35 q p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec14636_1774_1_72 (ec14636_1774_1_5 q p) ec14636_1774_1_140 (ec14636_1774_1_4 q p)))))) (ec14636_1774_1_163 q p ec14636_1774_1_55 Bool.true (nat_lit 624749) (ec14636_1774_1_165 q p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec14636_1774_1_20 (nat_lit 0) ec14636_1774_1_51 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec14636_1774_1_125 q p)) (ec14636_1774_1_166 q p (nat_lit 1) ec14636_1774_1_20 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7259824)) (ec14636_1774_1_149 q p)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec14636_1774_1_155 q p)) (ec14636_1774_1_160 q p)) (@Eq.refl Bool Bool.true)

private theorem ec14636_1937_1_4 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B_ge q p

private theorem ec14636_1937_1_11 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec14636_1937_1_5 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec14636_1937_1_5 q p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec14636_1937_1_5 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec14636_1937_1_5 q p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec14636_1937_1_5 q p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec14636_1937_1_5 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec14636_1937_1_5 q p) → @LE.le Real Real.instLE (ec14636_1937_1_5 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec14636_1937_1_5 q p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec14636_1937_1_5 q p)

private theorem ec14636_1937_1_35 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec14636_1937_1_5 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec14636_1937_1_5 q p) ec14636_1937_1_13)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec14636_1937_1_5 q p) ec14636_1937_1_13)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec14636_1937_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec14636_1937_1_5 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec14636_1937_1_5 q p) → @LE.le Real Real.instLE (ec14636_1937_1_5 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec14636_1937_1_5 q p) ec14636_1937_1_13) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec14636_1937_1_11 q p ec14636_1937_1_13 (@Eq.refl Bool Bool.true)).2

private theorem ec14636_1937_1_60 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec14636_1937_1_40 ec14636_1937_1_16) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec14636_1937_1_16) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec14636_1937_1_16) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec14636_1937_1_40 ec14636_1937_1_16 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

private theorem ec14636_1937_1_87 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec14636_1937_1_17 ec14636_1937_1_84 ec14636_1937_1_17 ec14636_1937_1_84 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40004) ec14636_1937_1_17 ec14636_1937_1_84

private theorem ec14636_1937_1_89 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec14636_1937_1_17 ec14636_1937_1_84 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec14636_1937_1_17 ec14636_1937_1_84) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec14636_1937_1_17 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40004) ec14636_1937_1_17 ec14636_1937_1_84

private theorem ec14636_1937_1_90 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec14636_1937_1_17 ec14636_1937_1_84 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec14636_1937_1_17 ec14636_1937_1_84) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec14636_1937_1_17 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40004) ec14636_1937_1_17 ec14636_1937_1_84

private theorem ec14636_1937_1_118 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec14636_1937_1_17 ec14636_1937_1_84 ec14636_1937_1_6 ec14636_1937_1_31 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40004) ec14636_1937_1_17 ec14636_1937_1_84 ec14636_1937_1_6 ec14636_1937_1_72 ec14636_1937_1_31 ec14636_1937_1_87

private theorem ec14636_1937_1_124 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1394064) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1394064) ec14636_1937_1_45 (ec14636_1937_1_123 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1394064) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1394064) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1394064) ec14636_1937_1_45 (ec14636_1937_1_123 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec14636_1937_1_45 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1394064) ec14636_1937_1_45 (ec14636_1937_1_123 q p)

private theorem ec14636_1937_1_125 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1394064) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1394064) ec14636_1937_1_45 (ec14636_1937_1_123 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1394064) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1394064) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1394064) ec14636_1937_1_45 (ec14636_1937_1_123 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec14636_1937_1_45 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1394064) ec14636_1937_1_45 (ec14636_1937_1_123 q p)

private theorem ec14636_1937_1_126 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1394064) ec14636_1937_1_45 (ec14636_1937_1_123 q p) ec14636_1937_1_45 (ec14636_1937_1_123 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1394064) ec14636_1937_1_45 (ec14636_1937_1_123 q p)

private theorem ec14636_1937_1_127 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1394064) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1394064) ec14636_1937_1_45 (ec14636_1937_1_123 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1394064) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1394064) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1394064) ec14636_1937_1_45 (ec14636_1937_1_123 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1394064) ec14636_1937_1_45 (ec14636_1937_1_123 q p)

private theorem ec14636_1937_1_129 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec14636_1937_1_128 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec14636_1937_1_128 q p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec14636_1937_1_128 q p) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec14636_1937_1_128 q p)

private theorem ec14636_1937_1_130 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec14636_1937_1_128 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec14636_1937_1_128 q p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec14636_1937_1_128 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec14636_1937_1_128 q p)

private theorem ec14636_1937_1_131 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec14636_1937_1_128 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec14636_1937_1_128 q p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec14636_1937_1_128 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec14636_1937_1_128 q p)

private theorem ec14636_1937_1_132 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec14636_1937_1_128 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec14636_1937_1_128 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec14636_1937_1_128 q p)

private theorem ec14636_1937_1_133 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec14636_1937_1_128 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec14636_1937_1_128 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec14636_1937_1_128 q p)

private theorem ec14636_1937_1_134 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec14636_1937_1_128 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec14636_1937_1_128 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec14636_1937_1_128 q p)

private theorem ec14636_1937_1_135 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec14636_1937_1_128 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec14636_1937_1_128 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec14636_1937_1_128 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec14636_1937_1_128 q p)

private theorem ec14636_1937_1_138 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1394064) ec14636_1937_1_45 (ec14636_1937_1_123 q p) ec14636_1937_1_41 (ec14636_1937_1_119 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec14636_1937_1_127 q p ec14636_1937_1_41 ec14636_1937_1_75 (ec14636_1937_1_119 q p) (ec14636_1937_1_126 q p)

private theorem ec14636_1937_1_139 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1394064) ec14636_1937_1_45 (ec14636_1937_1_123 q p) ec14636_1937_1_38 (ec14636_1937_1_115 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec14636_1937_1_127 q p ec14636_1937_1_38 (ec14636_1937_1_48 q p) (ec14636_1937_1_115 q p) (ec14636_1937_1_138 q p)

private theorem ec14636_1937_1_140 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec14636_1937_1_72 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40004) ec14636_1937_1_17 ec14636_1937_1_84 (Nat.add ec14636_1937_1_33 ec14636_1937_1_39) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec14636_1937_1_72 (nat_lit 0) (ec14636_1937_1_18 ec14636_1937_1_6) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec14636_1937_1_88) (ec14636_1937_1_89 ec14636_1937_1_6 ec14636_1937_1_72 ec14636_1937_1_31 ec14636_1937_1_87) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec14636_1937_1_88 ec14636_1937_1_33 ec14636_1937_1_39 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec14636_1937_1_88 ec14636_1937_1_26 Bool.true (nat_lit 9999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec14636_1937_1_88 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec14636_1937_1_19 (nat_lit 0) ec14636_1937_1_22 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec14636_1937_1_88) (ec14636_1937_1_90 (nat_lit 1) ec14636_1937_1_19 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec14636_1937_1_118) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec14636_1937_1_88 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) ec14636_1937_1_19) ec14636_1937_1_72 ec14636_1937_1_25 ec14636_1937_1_28 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec14636_1937_1_88 ec14636_1937_1_19 ec14636_1937_1_24 (nat_lit 10000) (ec14636_1937_1_89 (nat_lit 1) ec14636_1937_1_19 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec14636_1937_1_118)) (ec14636_1937_1_90 ec14636_1937_1_6 ec14636_1937_1_72 ec14636_1937_1_31 ec14636_1937_1_87) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec14636_1937_1_72 ec14636_1937_1_19 Bool.false (nat_lit 10000) (nat_lit 0) ec14636_1937_1_60)))

private theorem ec14636_1937_1_141 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1394064) ec14636_1937_1_45 (ec14636_1937_1_123 q p) ec14636_1937_1_36 (ec14636_1937_1_113 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec14636_1937_1_127 q p ec14636_1937_1_36 (ec14636_1937_1_12 q p) (ec14636_1937_1_113 q p) (ec14636_1937_1_139 q p)

private theorem ec14636_1937_1_142 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1394064) ec14636_1937_1_45 (ec14636_1937_1_123 q p)) (ec14636_1937_1_12 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec14636_1937_1_45 ec14636_1937_1_36) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec14636_1937_1_125 q p ec14636_1937_1_36 (ec14636_1937_1_12 q p) (ec14636_1937_1_113 q p) (ec14636_1937_1_139 q p)

private theorem ec14636_1937_1_143 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1394064) ec14636_1937_1_45 (ec14636_1937_1_123 q p) ec14636_1937_1_34 ec14636_1937_1_111 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec14636_1937_1_127 q p ec14636_1937_1_34 (ec14636_1937_1_49 q p) ec14636_1937_1_111 (ec14636_1937_1_141 q p)

private theorem ec14636_1937_1_144 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1394064) ec14636_1937_1_45 (ec14636_1937_1_123 q p) ec14636_1937_1_29 ec14636_1937_1_102 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec14636_1937_1_127 q p ec14636_1937_1_29 ec14636_1937_1_7 ec14636_1937_1_102 (ec14636_1937_1_143 q p)

private theorem ec14636_1937_1_145 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1394064) ec14636_1937_1_45 (ec14636_1937_1_123 q p) ec14636_1937_1_27 ec14636_1937_1_92 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec14636_1937_1_127 q p ec14636_1937_1_27 ec14636_1937_1_8 ec14636_1937_1_92 (ec14636_1937_1_144 q p)

private theorem ec14636_1937_1_146 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1394064) ec14636_1937_1_45 (ec14636_1937_1_123 q p) ec14636_1937_1_23 ec14636_1937_1_82 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec14636_1937_1_127 q p ec14636_1937_1_23 ec14636_1937_1_9 ec14636_1937_1_82 (ec14636_1937_1_145 q p)

private theorem ec14636_1937_1_147 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1394064) ec14636_1937_1_45 (ec14636_1937_1_123 q p) ec14636_1937_1_15 ec14636_1937_1_43 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec14636_1937_1_127 q p ec14636_1937_1_15 ec14636_1937_1_46 ec14636_1937_1_43 (ec14636_1937_1_146 q p)

private theorem ec14636_1937_1_148 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1394064) ec14636_1937_1_45 (ec14636_1937_1_123 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec14636_1937_1_46) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec14636_1937_1_45 ec14636_1937_1_15) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec14636_1937_1_124 q p ec14636_1937_1_15 ec14636_1937_1_46 ec14636_1937_1_43 (ec14636_1937_1_146 q p)

private theorem ec14636_1937_1_149 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1394064) ec14636_1937_1_45 (ec14636_1937_1_123 q p) ec14636_1937_1_3 ec14636_1937_1_30 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec14636_1937_1_127 q p ec14636_1937_1_3 ec14636_1937_1_10 ec14636_1937_1_30 (ec14636_1937_1_147 q p)

private theorem ec14636_1937_1_150 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec14636_1937_1_10 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec14636_1937_1_20 ec14636_1937_1_8) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec14636_1937_1_128 q p) (Nat.add ec14636_1937_1_93 ec14636_1937_1_53) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec14636_1937_1_130 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec14636_1937_1_20 ec14636_1937_1_8) ec14636_1937_1_10 ec14636_1937_1_93 ec14636_1937_1_53 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec14636_1937_1_128 q p) ec14636_1937_1_20 ec14636_1937_1_8 ec14636_1937_1_63 ec14636_1937_1_65 (ec14636_1937_1_133 q p ec14636_1937_1_9 ec14636_1937_1_61 (nat_lit 4) (ec14636_1937_1_124 q p ec14636_1937_1_23 ec14636_1937_1_9 ec14636_1937_1_82 (ec14636_1937_1_145 q p))) (ec14636_1937_1_124 q p ec14636_1937_1_27 ec14636_1937_1_8 ec14636_1937_1_92 (ec14636_1937_1_144 q p))) (ec14636_1937_1_125 q p ec14636_1937_1_3 ec14636_1937_1_10 ec14636_1937_1_30 (ec14636_1937_1_147 q p))

private theorem ec14636_1937_1_151 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec14636_1937_1_128 q p) (Nat.add ec14636_1937_1_93 ec14636_1937_1_53) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec14636_1937_1_150 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10000) (nat_lit 4) (nat_lit 2) (nat_lit 625) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true))

private theorem ec14636_1937_1_152 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec14636_1937_1_128 q p) (Nat.mul (Nat.succ (nat_lit 7999)) ec14636_1937_1_109) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec14636_1937_1_134 q p ec14636_1937_1_109 Bool.false (nat_lit 7999) (ec14636_1937_1_151 q p)

private theorem ec14636_1937_1_153 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec14636_1937_1_128 q p) ec14636_1937_1_91 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec14636_1937_1_128 q p) (Nat.add ec14636_1937_1_110 ec14636_1937_1_91) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec14636_1937_1_135 q p ec14636_1937_1_110 ec14636_1937_1_91 Bool.false Bool.false (ec14636_1937_1_152 q p)

private theorem ec14636_1937_1_154 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec14636_1937_1_128 q p) (Nat.add ec14636_1937_1_97 ec14636_1937_1_107) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec14636_1937_1_135 q p ec14636_1937_1_97 ec14636_1937_1_107 Bool.false Bool.false (ec14636_1937_1_134 q p ec14636_1937_1_94 Bool.false (nat_lit 124) (ec14636_1937_1_131 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec14636_1937_1_46) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec14636_1937_1_7) ec14636_1937_1_59 ec14636_1937_1_70 (ec14636_1937_1_133 q p ec14636_1937_1_46 ec14636_1937_1_56 (nat_lit 594) (ec14636_1937_1_148 q p)) (ec14636_1937_1_132 q p ec14636_1937_1_7 ec14636_1937_1_66 (nat_lit 256) (ec14636_1937_1_125 q p ec14636_1937_1_29 ec14636_1937_1_7 ec14636_1937_1_102 (ec14636_1937_1_143 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)).1)) (ec14636_1937_1_134 q p ec14636_1937_1_106 Bool.false (nat_lit 7999) (ec14636_1937_1_131 q p ec14636_1937_1_75 (ec14636_1937_1_12 q p) ec14636_1937_1_81 ec14636_1937_1_74 (ec14636_1937_1_124 q p ec14636_1937_1_41 ec14636_1937_1_75 (ec14636_1937_1_119 q p) (ec14636_1937_1_126 q p)) (ec14636_1937_1_142 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec14636_1937_1_72 (ec14636_1937_1_5 q p) (ec14636_1937_1_4 q p) ec14636_1937_1_140)))

private theorem ec14636_1937_1_155 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec14636_1937_1_128 q p) (Nat.add ec14636_1937_1_85 ec14636_1937_1_117) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec14636_1937_1_135 q p ec14636_1937_1_85 ec14636_1937_1_117 Bool.false Bool.false (ec14636_1937_1_134 q p ec14636_1937_1_83 Bool.false (nat_lit 106249) (ec14636_1937_1_130 q p ec14636_1937_1_19 ec14636_1937_1_46 ec14636_1937_1_52 ec14636_1937_1_57 (ec14636_1937_1_124 q p (nat_lit 1) ec14636_1937_1_19 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1394064)) (ec14636_1937_1_149 q p)) (ec14636_1937_1_125 q p ec14636_1937_1_15 ec14636_1937_1_46 ec14636_1937_1_43 (ec14636_1937_1_146 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec14636_1937_1_46 ec14636_1937_1_19 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo))) (ec14636_1937_1_135 q p ec14636_1937_1_104 ec14636_1937_1_108 Bool.false Bool.false (ec14636_1937_1_134 q p ec14636_1937_1_101 Bool.false (nat_lit 7) (ec14636_1937_1_130 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6000) (ec14636_1937_1_12 q p)) (ec14636_1937_1_49 q p) ec14636_1937_1_76 ec14636_1937_1_71 (ec14636_1937_1_133 q p (ec14636_1937_1_12 q p) ec14636_1937_1_73 (nat_lit 6000) (ec14636_1937_1_124 q p ec14636_1937_1_36 (ec14636_1937_1_12 q p) (ec14636_1937_1_113 q p) (ec14636_1937_1_139 q p))) (ec14636_1937_1_125 q p ec14636_1937_1_34 (ec14636_1937_1_49 q p) ec14636_1937_1_111 (ec14636_1937_1_141 q p)) (ec14636_1937_1_35 q p).2.1)) (ec14636_1937_1_134 q p ec14636_1937_1_105 Bool.false (nat_lit 7) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec14636_1937_1_128 q p) (ec14636_1937_1_48 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5000) (ec14636_1937_1_12 q p)) ec14636_1937_1_77 ec14636_1937_1_79 (ec14636_1937_1_124 q p ec14636_1937_1_38 (ec14636_1937_1_48 q p) (ec14636_1937_1_115 q p) (ec14636_1937_1_138 q p)) (ec14636_1937_1_132 q p (ec14636_1937_1_12 q p) ec14636_1937_1_74 (nat_lit 5000) (ec14636_1937_1_142 q p)) (ec14636_1937_1_11 q p ec14636_1937_1_14 (@Eq.refl Bool Bool.true)).2.2.1)))

private theorem ec14636_1937_1_156 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec14636_1937_1_128 q p) (Nat.add ec14636_1937_1_110 ec14636_1937_1_91) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec14636_1937_1_153 q p (ec14636_1937_1_134 q p ec14636_1937_1_86 Bool.false (nat_lit 31999) (ec14636_1937_1_130 q p ec14636_1937_1_46 ec14636_1937_1_9 ec14636_1937_1_56 ec14636_1937_1_62 (ec14636_1937_1_148 q p) (ec14636_1937_1_125 q p ec14636_1937_1_23 ec14636_1937_1_9 ec14636_1937_1_82 (ec14636_1937_1_145 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)))

private theorem ec14636_1937_1_157 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec14636_1937_1_128 q p) (Nat.add ec14636_1937_1_99 ec14636_1937_1_114) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec14636_1937_1_135 q p ec14636_1937_1_99 ec14636_1937_1_114 Bool.false Bool.false (ec14636_1937_1_134 q p ec14636_1937_1_96 Bool.false (nat_lit 7999) (ec14636_1937_1_130 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec14636_1937_1_7) ec14636_1937_1_8 ec14636_1937_1_69 ec14636_1937_1_64 (ec14636_1937_1_133 q p ec14636_1937_1_7 ec14636_1937_1_67 (nat_lit 4) (ec14636_1937_1_124 q p ec14636_1937_1_29 ec14636_1937_1_7 ec14636_1937_1_102 (ec14636_1937_1_143 q p))) (ec14636_1937_1_125 q p ec14636_1937_1_27 ec14636_1937_1_8 ec14636_1937_1_92 (ec14636_1937_1_144 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 625) (nat_lit 4) (nat_lit 5) (@Eq.refl Bool Bool.true)))) (ec14636_1937_1_154 q p)

private theorem ec14636_1937_1_158 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec14636_1937_1_128 q p) (Nat.add ec14636_1937_1_98 ec14636_1937_1_116) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec14636_1937_1_135 q p ec14636_1937_1_98 ec14636_1937_1_116 Bool.false Bool.false (ec14636_1937_1_134 q p ec14636_1937_1_95 Bool.false (nat_lit 7999) (ec14636_1937_1_130 q p ec14636_1937_1_10 ec14636_1937_1_75 ec14636_1937_1_55 ec14636_1937_1_80 (ec14636_1937_1_124 q p ec14636_1937_1_3 ec14636_1937_1_10 ec14636_1937_1_30 (ec14636_1937_1_147 q p)) (ec14636_1937_1_125 q p ec14636_1937_1_41 ec14636_1937_1_75 (ec14636_1937_1_119 q p) (ec14636_1937_1_126 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec14636_1937_1_72 Bool.false (nat_lit 10000) (nat_lit 1) ec14636_1937_1_60))) (ec14636_1937_1_156 q p)

private theorem ec14636_1937_1_159 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec14636_1937_1_128 q p) ec14636_1937_1_121 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec14636_1937_1_128 q p) (Nat.add ec14636_1937_1_122 ec14636_1937_1_121) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec14636_1937_1_135 q p ec14636_1937_1_122 ec14636_1937_1_121 Bool.false Bool.false (ec14636_1937_1_158 q p)

private theorem ec14636_1937_1_160 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec14636_1937_1_128 q p) (Nat.add ec14636_1937_1_122 ec14636_1937_1_121) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec14636_1937_1_159 q p (ec14636_1937_1_157 q p)

private theorem ec14636_1937_1_161 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec14636_1937_1_128 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec14636_1937_1_128 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec14636_1937_1_128 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec14636_1937_1_135 q p

private theorem ec14636_1937_1_165 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1394064) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1394064) ec14636_1937_1_45 (ec14636_1937_1_123 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1394064) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1394064) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1394064) ec14636_1937_1_45 (ec14636_1937_1_123 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec14636_1937_1_45 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec14636_1937_1_125 q p

private theorem ec14636_1937_1_166 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec14636_1937_1_128 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec14636_1937_1_128 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec14636_1937_1_134 q p

private theorem ec14636_1937_1_167 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec14636_1937_1_128 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec14636_1937_1_128 q p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec14636_1937_1_128 q p) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec14636_1937_1_129 q p

private theorem ec14636_1937_1_169 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), Not (@LE.le Real Real.instLE (ec14636_1937_1_42 q p) (ec14636_1937_1_44 q p)) → False :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Not (@LE.le Real Real.instLE (ec14636_1937_1_42 q p) (ec14636_1937_1_44 q p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 1394064) ec14636_1937_1_45 (ec14636_1937_1_123 q p) (Nat.add ec14636_1937_1_136 ec14636_1937_1_137) (ec14636_1937_1_161 q p ec14636_1937_1_136 ec14636_1937_1_137 Bool.true Bool.false (ec14636_1937_1_161 q p ec14636_1937_1_112 ec14636_1937_1_120 Bool.true Bool.false (ec14636_1937_1_161 q p ec14636_1937_1_103 ec14636_1937_1_58 Bool.true Bool.true (ec14636_1937_1_166 q p ec14636_1937_1_100 Bool.true (nat_lit 7) (ec14636_1937_1_167 q p (ec14636_1937_1_164 q p) (ec14636_1937_1_162 q p) ec14636_1937_1_68 ec14636_1937_1_78 (ec14636_1937_1_124 q p ec14636_1937_1_34 (ec14636_1937_1_164 q p) ec14636_1937_1_111 (ec14636_1937_1_141 q p)) (ec14636_1937_1_165 q p ec14636_1937_1_38 (ec14636_1937_1_162 q p) (ec14636_1937_1_115 q p) (ec14636_1937_1_138 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec14636_1937_1_163 q p) (ec14636_1937_1_168 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec14636_1937_1_168 q p) (ec14636_1937_1_163 q p) h) ((ec14636_1937_1_35 q p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec14636_1937_1_72 (ec14636_1937_1_5 q p) ec14636_1937_1_140 (ec14636_1937_1_4 q p)))))) (ec14636_1937_1_166 q p ec14636_1937_1_54 Bool.true (nat_lit 106249) (ec14636_1937_1_167 q p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec14636_1937_1_19 (nat_lit 0) ec14636_1937_1_51 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec14636_1937_1_128 q p)) (ec14636_1937_1_165 q p (nat_lit 1) ec14636_1937_1_19 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1394064)) (ec14636_1937_1_149 q p)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec14636_1937_1_155 q p)) (ec14636_1937_1_160 q p)) (@Eq.refl Bool Bool.true)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- Pulse input and controller sites are admissible for the mirror estimate. -/
theorem mirrorData {q : ℕ} (p : Params q) :
    MirrorData p.T p.K0sites p.Kinsites p.Ssites where
  one_le := by exact (@Classical.byContradiction (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))))) fun (h : Not (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120)))))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 94371840) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 94371840))))) (Nat.add (Nat.add (Nat.add (Nat.mul (nat_lit 7864320) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) (Nat.mul (nat_lit 1048577) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) (nat_lit 1)))) (Nat.mul (Nat.succ (nat_lit 7864319)) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1))))))) (Nat.add (Nat.mul (Nat.succ (nat_lit 6815742)) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) (nat_lit 1)))) (Nat.mul (Nat.succ (nat_lit 7864319)) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 94371840) (nat_lit 1))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 94371840)))))) (Nat.add (Nat.add (Nat.mul (nat_lit 7864320) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) (Nat.mul (nat_lit 1048577) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) (nat_lit 1)))) (Nat.mul (Nat.succ (nat_lit 7864319)) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1))))))) (Nat.add (Nat.mul (Nat.succ (nat_lit 6815742)) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) (nat_lit 1)))) (Nat.mul (Nat.succ (nat_lit 7864319)) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))))) Bool.true Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 94371840) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 94371840)))))) (Nat.add (Nat.mul (nat_lit 7864320) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) (Nat.mul (nat_lit 1048577) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) (nat_lit 1)))) (Nat.mul (Nat.succ (nat_lit 7864319)) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))))) Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840)
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 94371840)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7864320) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048577) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (Nat.mul (nat_lit 7864320) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) (Nat.mul (nat_lit 1048577) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 94371840)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1))) (nat_lit 7864320) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 94371840))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1))
    (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 94371840))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil
    (nat_lit 94371840))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 94371840)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p)))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 94371840))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 94371840)))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) (nat_lit 1)) (nat_lit 1048577) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true
    (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 94371840))))) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 94371840)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840)
    (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 94371840))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 94371840))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true
    (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 94371840))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 94371840)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 94371840)))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 35913732))))) (Nat.add (Nat.add (Nat.mul (nat_lit 65536) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)))) (Nat.mul (nat_lit 1048577) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)))) (nat_lit 1)))) (Nat.mul (Nat.succ (nat_lit 65535)) (Nat.add (Nat.mul (nat_lit 120) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7864320) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048577) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (Nat.mul (nat_lit 7864320) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 35913732) (nat_lit 1))))) (Nat.mul (nat_lit 1048577) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120)))))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 35913732)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)))) (nat_lit 7864320) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 35913732))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 35913732)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 35913732)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk
    (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 35913732)))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)))) (nat_lit 1)) (nat_lit 1048577) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 35913732))))) (nat_lit 1) (@OfNat.ofNat Real
    (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 35913732)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 35913732))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 35913732) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 35913732))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real
    (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 35913732))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 35913732)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 35913732)))))))))) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 35913732)))))) (Nat.add (Nat.mul (nat_lit 65536) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 35913732) (nat_lit 1)))) (Nat.mul (nat_lit 1048577) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)))) (nat_lit 1)))) (Nat.mul (Nat.succ (nat_lit 65535)) (Nat.add (Nat.mul (nat_lit 120) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1))))) Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 35913732) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 35913732)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale
    (nat_lit 1048577) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (Nat.mul (nat_lit 65536) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)))) (Nat.mul (nat_lit 1048577) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 35913732)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1))) (nat_lit 65536) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732)
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 35913732))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120)))))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 35913732))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 35913732))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 35913732)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 35913732) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 35913732))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 35913732)))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)))) (nat_lit 1)) (nat_lit 1048577) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732)
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 35913732))))) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 35913732)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732)
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 35913732))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 35913732)))
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 35913732))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true
    (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 35913732)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 35913732) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 35913732)))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4456456) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4456456))))) (Nat.add (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)))) (nat_lit 1))) (Nat.add (Nat.mul (nat_lit 65536) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1))))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1))) (Nat.mul (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)))) (nat_lit 1)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048577) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (Nat.mul (nat_lit 65536) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456)
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1))))) (Nat.mul (nat_lit 1048577) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4456456) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4456456)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)))) (nat_lit 65536) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456)
    (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4456456))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)
    (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4456456)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120)))))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4456456)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120)))))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4456456)))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)))) (nat_lit 1)) (nat_lit 1048577) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)))
    (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4456456))))) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4456456)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456)
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4456456))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil
    (nat_lit 4456456))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4456456))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4456456)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4456456) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4456456)))))))))) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4456456) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4456456)))))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456)
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)))) (nat_lit 1))) (Nat.add (Nat.mul (nat_lit 65536) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1))))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1))) (Nat.mul (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)))) (nat_lit 1))))) Bool.true Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456)
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4456456)))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120)))) (@OfNat.ofNat Real (nat_lit 1)
    (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4456456))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4456456))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4456456))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4456456)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4456456) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4456456)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)) (@HPow.hPow Real Nat Real
    (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4456456))))) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4456456)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4456456) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4456456))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4456456))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4456456) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4456456))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4456456) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4456456)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat
    (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4456456))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120)))) h)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))
    (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4456456)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (@OfNat.ofNat Real
    (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (Nat.mul (nat_lit 65536) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1))))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1))) (Nat.mul (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)))) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1))))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4456456)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)))) (nat_lit 65536) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)
    (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4456456))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4456456)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456)
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4456456)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4456456)))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale
    (nat_lit 1048576) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1))) (Nat.mul (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat
    (nat_lit 120) (instOfNatNat (nat_lit 120))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4456456))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4456456))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1))))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4456456))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)
    (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4456456)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120)))))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4456456)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120)))))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4456456)))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)))) (nat_lit 1)) (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)))
    (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4456456))))) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4456456)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456)
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4456456))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil
    (nat_lit 4456456))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4456456))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4456456)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4456456) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4456456))))))))))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))))).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven
    (nat_lit 60))).1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 35913732)))))) (Nat.add (Nat.mul (nat_lit 120) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)))) Bool.false (nat_lit 65535) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 35913732)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 120) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))))) (Nat.mul (nat_lit 120) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 35913732) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat
    (nat_lit 120) (instOfNatNat (nat_lit 120))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 35913732)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)))) (nat_lit 120) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 35913732))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732)
    (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 35913732)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 35913732))))))))
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 35913732))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real
    (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 35913732))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat
    (nat_lit 120) (instOfNatNat (nat_lit 120))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 35913732))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 35913732)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 35913732) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35913732) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35913732) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 35913732)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))) (@Eq.refl Bool Bool.true)).2.2.1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840)
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 94371840)))))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1))))) Bool.false (nat_lit 7864319) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil
    (nat_lit 94371840)))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true
    (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 94371840))))) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 94371840)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 94371840))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 94371840))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Nat.cast Real Real.instNatCast
    (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 94371840))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 94371840)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 94371840)
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 94371840))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840)
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 94371840))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 94371840) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 94371840)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 94371840))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))
    (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true
    (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k_ge q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)))) (Nat.add (Nat.mul (Nat.succ (nat_lit 1)) (Nat.add
    (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (nat_lit 1)))) (Nat.add (Nat.mul (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)))))) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))))) (Nat.mul (Nat.succ (nat_lit 1)) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (nat_lit 1)))) (Nat.add (Nat.mul (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)))) Bool.true Bool.false
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))))) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (nat_lit 1))) Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)))) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast
    (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))))))) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real
    (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (Nat.mul (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real
    (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (nat_lit 1)) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)))) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real
    (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1)
    (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil
    (nat_lit 94371840)))))) (Nat.mul (Nat.succ (nat_lit 6815742)) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) (nat_lit 1)))) (Nat.mul (Nat.succ (nat_lit 7864319)) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1))))) Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 94371840) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 94371840)))))) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) (nat_lit 1))) Bool.true (nat_lit 6815742) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 94371840)))))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk
    (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 94371840))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 94371840))))) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 94371840)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 94371840) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 94371840))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 94371840))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 94371840))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 94371840) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 94371840)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 94371840))))))))) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 94371840)))))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) Bool.false (nat_lit 7864319) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 94371840)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 94371840))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true
    (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 94371840)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 94371840)))))))
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 94371840))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840)
    (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 94371840))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 94371840))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840)
    (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 94371840)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94371840) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 94371840) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94371840) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 94371840)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p)) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k_le q p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)))) (Nat.add (Nat.mul (Nat.succ (nat_lit 1)) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (nat_lit 1)))) (Nat.add (Nat.mul (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
    (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2)
    (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)))))) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))))) (Nat.mul (Nat.succ (nat_lit 1)) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (nat_lit 1)))) (Nat.add (Nat.mul (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)))) Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil
    (nat_lit 12))))) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (nat_lit 1))) Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)))) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))))))) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2)
    (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (Nat.mul (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (nat_lit 1)) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1)
    (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)))) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat
    (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast
    (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k_ge q p)))))))) (@Eq.refl Bool Bool.true))
  origin := by simp [K0sites]
  subset := Finset.subset_insert _ _
  upper := by simp [K0sites, p.W_pos.le]
  zero_cone P hP hcone := by
    intro x hx
    simp only [K0sites, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · simp
    · simpa [plane_inner] using (mul_nonneg hP.le p.W_pos.le)
    · simpa [plane_inner, ← add_mul] using
        mul_nonpos_of_nonpos_of_nonneg (show P 0 + P 1 ≤ 0 by linarith) p.W_pos.le
  same_support P _ hcone x hx := by
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · refine ⟨0, by simp [K0sites], ?_⟩
      simp [plane_inner, lowerSite]
      linarith only [mul_le_mul_of_nonneg_left hcone p.W_pos.le]
    · exact ⟨x, hx', le_rfl⟩
  shared := p.zero_mem_Ssites
  lower := by
    have he : 0 ≤ p.extent := pow_nonneg p.B_pos.le _
    intro x hx
    simp only [Ssites, common, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with (rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    all_goals simp [upTip, lowerSite, p.W_pos.le, pow_nonneg p.B_pos.le, he]
  axis := by
    have ht : p.T ≤ p.extent := by exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec14636_1774_1_42 q p) (ec14636_1774_1_44 q p)) (ec14636_1774_1_169 q p))
    refine ⟨-p.extent, p.extent, neg_le_neg ht, ht, by simp [Ssites], by simp [Ssites], ?_⟩
    have hw : p.W ≤ p.extent := by exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec14636_1937_1_42 q p) (ec14636_1937_1_44 q p)) (ec14636_1937_1_169 q p))
    have he : 0 ≤ p.extent := p.W_pos.le.trans hw
    simp [K0sites, he, hw, (neg_nonpos.mpr he).trans p.W_pos.le,
      (neg_nonpos.mpr p.W_pos.le).trans he]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Integration_Foundation
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Initial labels and scales of a pulse

Encoding of the labels as algebraic integers, initial view with variants
for pricing, and choice of scales satisfying numerical bounds.
-/

section
noncomputable section

open Filter NumberField
open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

/-!
## Arithmetic of the initial labels

We run a pulse on three independent labels (subsequently the label
set will be extended many times). Two labels are vectors of independent
digits, the third is a permutation of lanes. We encode the digit
vectors by one vector of pairs (lead, full) of algebraic integers
using fixed representatives.

See "Input and assigned degree" in the pulse construction. In particular:

* Low and high pulses are built the same way. In the high case we won't
  use the second digit label or the second component.
* We don't store all coefficients of the paper's polynomial, just the
  leading signal and full value at `α`.
-/

namespace Initial

variable {K : Type} [Field K] [NumberField K] (Q : DigitPrime K)
variable {q n : ℕ}

variable (l : Fin n) (e : Labels Q.q n)

lemma res_fst : Q.res (input Q l e).1 = e.1.1 l :=
  Q.res_repOne _

end Initial

namespace Initial

/-!
## The initial tensor before constructing a pulse

Independent labels as in the mirror bound, times one more independent
vector. When applying the birth cost estimates we'll keep track of the
price in three variants:

* the tensor itself;
* with copies of the added vector (`extra`);
* with the reveal from the mirror bound as well.

We also define the toll for such extra copies, a difference of widths.
-/

open Reflection.Mirror

variable {q : ℕ} (p : Params q) (n : ℕ)

variable {n}

variable (n)

variable [Fact q.Prime]
open scoped Classical

lemma start_extra (D : Finset Plane) :
    ((start p n).view ⊔ extra D : View Plane (Labels q n)) =
      (baseView q n p.Ssites p.Kinsites).prod (View.copies (p.Kinsites ∪ D) id) := by
  ext
  simp only [extra, View.rel_sup, View.rel_prod, View.rel_copies, Finset.mem_union,
    or_imp, and_assoc, id_eq]

lemma start_extra_reveal (D : Finset Plane) :
    ((start p n).view ⊔ extra D ⊔ reveal : View Plane (Labels q n)) =
      (baseView q n p.Ssites p.Kinsites ⊔ View.copy !₂[-1, 1] permuted).prod
        (View.copies (p.Kinsites ∪ D) id) := by
  rw [start_extra]
  ext
  simp only [reveal, View.rel_sup, View.rel_prod, View.rel_copy, Function.comp_apply]
  exact and_right_comm

end Initial

/-!
## Choosing parameters of pulses

We take the parameter `B` in `Params` equal to the promised precision `R`
for each digit. We give the choice `Tuned` and discharge needed numerical
conditions. In fact a fixed exponent/cost bound (independent even of
the field/prime) will suffice in the low-digit and raw high seed conclusions.
-/

open Primes

lemma exponent_pos : 0 < exponent := by decide

variable {K : Type} [Field K] [NumberField K] (Q : DigitPrime K)
variable {sa : ScaleParams} {s : Scale Q.q sa}

variable {Q} {p : Params Q.q} {d : Digit s}

namespace Tuned

lemma τ (h : Tuned Q p d) : p.B⁻¹ ≤ d.τ := by
  rw [h.B, ← d.τ_sq]
  exact pow_le_of_le_one d.τ_pos.le d.τ_le_one (by decide)

lemma accuracy (h : Tuned Q p d) : p.B⁻¹ ≤ exponent / d.R := by
  rw [h.B, ← one_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast exponent_pos) d.R_pos.le

end Tuned

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Integration_Realization
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.cell_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.Window.trims_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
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

namespace Realization

variable {Q} {n : ℕ} {p : Params Q.q} (r : Realization Q p n)

lemma pulse : Pulse r.setup r.out :=
  ⟨_, r.final, rfl⟩

variable (D : Finset Plane)

lemma reduced_pulse : Pulse (r.reduced D) (sigMap Q.res r.o) := by
  have hp := Pulse.map (V' := r.star D)
    (Q.res.comp (RingHom.fst (𝓞 K) (𝓞 K))) (r.le_star D) r.pulse
  exact hp

/-- The mirror reveal of this reduced pulse is already defined over the
initial labels; consequently its price increment can be bounded from
below using the birth comparison. -/
lemma copy_b :
    View.copy !₂[-1, 1] (Function.swap (r.reduced D).b) = Initial.reveal.comap r.f := by
  have hb : Function.swap (r.reduced D).b =
      (Reflection.Mirror.permuted ∘ Prod.fst) ∘ r.f := by
    funext e l
    change Q.res (r.setup.Y ((r.setup.ctrl e).symm l) e).1 = _
    rw [r.ctrl, r.input]
    exact Initial.res_fst _ _ _
  rw [hb]
  rfl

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

namespace Initial

/-! ### Before extensions, the prices are simple -/

variable {q : ℕ} [Fact q.Prime] (p : Params q) (n : ℕ)
variable (J : ColdPrice (ZMod q))

open scoped Classical

private lemma copies {F : Type} [Field F] (P : ColdPrice F)
    {X : Type} [Finite X] (s : Finset Plane) :
    P.center (View.copies s (id : X → X)) = (Cell.hull s).width * Real.log (Nat.card X) := by
  rw [Price.center_copies, Cell.width_hull]

private lemma base_eq (H : ColdPrice K) :
    H.center (baseView q n p.Ssites p.Kinsites) = J.center (baseView q n p.Ssites p.Kinsites) := by
  change H.center ((View.copies _ id).prod (View.copies _ id)) =
    J.center ((View.copies _ id).prod (View.copies _ id))
  rw [Price.center_prod, Price.center_prod, copies, copies, copies, copies]

/-- Changing price and copying `A` on an extra set `D` increases
the price by exactly the corresponding toll. -/
private lemma cost_extra (H : ColdPrice K) (D : Finset Plane) :
    J.center ((start p n).view ⊔ extra D) = H.center (start p n).view + n * toll p D := by
  have hx : Cell.hull (p.Kinsites ∪ D) = p.Kin ⊔ Cell.hull D := by
    simp [Params.Kin, Cell.hull_eq_sup, Finset.sup_union]
  have hn : Real.log (Nat.card (Fin n → ZMod q)) = n * Real.log q := by
    simp [Nat.card_eq_fintype_card, ZMod.card, Real.log_pow]
  rw [start_extra]
  unfold start
  rw [Price.center_prod, Price.center_prod, copies, copies, hn, hx, base_eq p n J H]
  unfold toll Params.Kin
  ring

/-- Increment for revealing the permuted vector in the initial
tensor with extra copies. -/
private lemma cost_reveal (D : Finset Plane) :
    J.center ((start p n).view ⊔ extra D ⊔ reveal) - J.center ((start p n).view ⊔ extra D) =
    J.center (baseView q n p.Ssites p.Kinsites ⊔ View.copy !₂[-1, 1] permuted) -
      J.center (baseView q n p.Ssites p.Kinsites) := by
  rw [start_extra_reveal, start_extra, Price.center_prod, Price.center_prod,
    add_sub_add_right_eq_sub]

end Initial

namespace Realization

open Initial

variable [NumberField K] {Q : DigitPrime K} {n : ℕ} {p : Params Q.q}
variable (r : Realization Q p n)
variable (H : ColdPrice K) (J : ColdPrice (ZMod Q.q))
variable (D : Finset Plane)

/-! ### Transfer through all extensions -/

private lemma birth :
    H.center r.T.view + n * Initial.toll p D ≤ J.center (r.star D) + n / p.B ^ 120 := by
  obtain ⟨_, hb⟩ := r.born.nominal
  have h := (hb.interval_more (extra D) J).1
  rw [cost_extra p n J H] at h
  unfold star
  linarith only [h, (hb.interval H).2]

private lemma reveal_lb :
    J.center (baseView Q.q n p.Ssites p.Kinsites ⊔ View.copy !₂[-1, 1] permuted) -
      J.center (baseView Q.q n p.Ssites p.Kinsites) - n / p.B ^ 120 ≤
    J.center (r.star D ⊔ View.copy !₂[-1, 1] (Function.swap (r.reduced D).b)) -
      J.center (r.star D) := by
  rw [← cost_reveal p n J D, r.copy_b]
  obtain ⟨b, hb⟩ := r.born.nominal
  have h₁ : b ≤ J.center (r.star D ⊔ reveal.comap r.f) -
      J.center ((start p n).view ⊔ extra D ⊔ reveal) := by
    rw [star, sup_assoc, sup_assoc]
    exact (hb.interval_more (extra D ⊔ reveal) J).1
  have h₂ : J.center (r.star D) - J.center ((start p n).view ⊔ extra D) ≤ b + n / p.B ^ 120 :=
    (hb.interval_more (extra D) J).2
  linarith only [h₁, h₂]

private lemma mirror_error (p : Params Q.q) (n : ℕ) (I : ℝ) :
    n * (Real.log Q.q * I - (p.B ^ 110)⁻¹) ≤
      n * (Real.log Q.q * (I - 5 / p.T)) - n / p.B ^ 120 := by
  have hb : 1 ≤ p.B := by linarith [p.B_ge]
  have hq := Real.log_le_sub_one_of_pos (by exact_mod_cast Q.q_pos : (0 : ℝ) < Q.q)
  have h : (Real.log Q.q * 5 + 1) / p.T ≤ (p.B ^ 110)⁻¹ := by
    rw [← one_div, div_le_div_iff₀ p.T_pos (pow_pos p.B_pos _), one_mul,
      Params.T, show 120 = 10 + 110 from rfl, pow_add]
    exact mul_le_mul_of_nonneg_right
      (le_trans (by linarith [p.q_bound]) (le_self_pow₀ hb (by decide)))
      (pow_nonneg p.B_pos.le _)
  calc
    _ ≤ n * (Real.log Q.q * I - (Real.log Q.q * 5 + 1) / p.T) := by gcongr
    _ = _ := by unfold Params.T; ring

variable {sa : ScaleParams} {s : Scale Q.q sa} {d : Digit s}

/-- Every realization succeeds in the price estimates, on sufficiently
many lanes. -/
theorem priced_q846_oai (hm : MirrorBound) (hs : PulseSaturation)
    (h : Tuned Q p d) :
    ∀ᶠ n in atTop, ∀ r : Realization Q p n, r.Priced H J d := by
  filter_upwards [hm J.toPrice p.mirrorData] with n hn r
  constructor
  · intro D
    apply (r.birth H J D).trans
    rw [div_eq_mul_inv]
    have h₁ : 1 ≤ p.B := by linarith [p.B_ge]
    have h₂ : (p.B ^ 120)⁻¹ ≤ p.B⁻¹ :=
      inv_anti₀ p.B_pos (le_self_pow₀ h₁ (by decide))
    gcongr
    exact h₂.trans h.accuracy
  · intro D F hf
    have hb : (r.reduced D).MirrorBudget J :=
      (mirror_error p n _).trans ((sub_le_sub hn le_rfl).trans (r.reveal_lb J D))
    have hsat := hs h.secant h.τ d.τ_le_one (r.reduced_pulse D) hb hf
    unfold Saturation
    exact le_trans (by gcongr; exact h.accuracy) hsat

end Realization
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end
end

theorem solution : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Realization.priced_q846_oai := @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Realization.priced_q846_oai
