-- Prove2me | solution 1 for OAI.VelocityDetection.MachineTorus.analytic_result
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T09:44:45.87388+00:00
-- url     : https://prove2.me/submissions/0d64849f-aa3b-4bb4-ba65-d08b2565ddfa

import Mathlib
import Definitions.hex_94.hex_e7.Def_NavierStokesVelocity
import Definitions.hex_a6.hex_bc.Def_VelocityDetectionPrograms
import Definitions.hex_c7.hex_42.Def_OAIQ539Nsv002

section
-- module Solutions.OAIQ539NSV.Compat
namespace OAI

/-! Compatibility with the newer Lean core OpenAI's code was written against: lemmas it uses by
names this environment (Lean 4.33.1, Mathlib 0df444a) does not have yet. Each is the
corresponding `if_pos` / `if_neg` / `dif_pos` / `dif_neg`. The `dite` forms are stated as
`dite p a b`, not with the `if hp : p then …` notation: its eta-expanded lambdas form is a higher-order pattern
that `rw` cannot find (DepthThree, PeriodicTiling 2026-10-25). -/
section OAICompat434
theorem ite_eq_left {α : Sort _} {c : Prop} {_ : Decidable c} {a b : α} (h : c) :
    (if c then a else b) = a := if_pos h
theorem ite_eq_right {α : Sort _} {c : Prop} {_ : Decidable c} {a b : α} (h : ¬c) :
    (if c then a else b) = b := if_neg h
end OAICompat434

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_Model
attribute [-instance] _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets _root_.OAI.VelocityDetection.TailSpace.instCompleteSpaceSubtypeProdZeroAtInftyContinuousMapCoordRealAEEqFunVolumeMemAddSubgroupLpOfNatENNRealSubmoduleCompatible
attribute [-simp] _root_.OAI.VelocityDetection.Cylinder.join_split _root_.OAI.VelocityDetection.HeatKernels.integral_kernel _root_.OAI.VelocityDetection.HeatKernels.integral_normal _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.entry_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.TailSpace.Jets.glue_value _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_add _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.heat_zero _root_.OAI.VelocityDetection.TailSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.TailSpace.Jets.norm_translate _root_.OAI.VelocityDetection.TailSpace.Jets.productL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrictL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_entry _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_product _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_restrict _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_add _root_.OAI.VelocityDetection.TailSpace.Jets.translate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.translate_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_zero _root_.OAI.VelocityDetection.TailSpace.Jets.value_add _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSupportedCurve _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.TailSpace.Jets.value_product _root_.OAI.VelocityDetection.TailSpace.Jets.value_smul _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.TailSpace.eval_apply _root_.OAI.VelocityDetection.TailSpace.mul_apply _root_.OAI.VelocityDetection.TailSpace.norm_translate _root_.OAI.VelocityDetection.TailSpace.ofCompact_apply _root_.OAI.VelocityDetection.TailSpace.toC0_apply _root_.OAI.VelocityDetection.TailSpace.toL1_apply _root_.OAI.VelocityDetection.TailSpace.translate_add _root_.OAI.VelocityDetection.TailSpace.translate_apply _root_.OAI.VelocityDetection.TailSpace.translate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection
open scoped BigOperators Topology ContDiff
open Set Function Filter

theorem triangular_reduction (ν : ℝ) (a : VectorField 2) (w h : ScalarField 2)
    (ha : ∀ t, 0 ≤ t → ∀ x, divergence a t x = 0)
    (hw : ∀ t, 0 ≤ t → ∀ x,
      timeD w t x + advection a w t x = ν * laplacian w t x + h t x)
    (ha0 : ∀ x, a 0 x = 0) (hw0 : ∀ x, w 0 x = 0) :
    NavierStokes ν (liftVelocity a w) 0 (triangularForce ν a h) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht x i
    fin_cases i
    · change timeD (liftScalar (fun s y => a s y 0)) t x +
          advection (liftVelocity a w) (liftScalar (fun s y => a s y 0)) t x =
          -spatialD 0 0 t x + ν * laplacian (liftScalar (fun s y => a s y 0)) t x +
            horizontalResidual ν a t (horizontal x) 0
      simp only [timeD_lift, spatialD_zero, advection_lift, laplacian_lift]
      simp [liftScalar, horizontalResidual]
    · change timeD (liftScalar (fun s y => a s y 1)) t x +
          advection (liftVelocity a w) (liftScalar (fun s y => a s y 1)) t x =
          -spatialD 1 0 t x + ν * laplacian (liftScalar (fun s y => a s y 1)) t x +
            horizontalResidual ν a t (horizontal x) 1
      simp only [timeD_lift, spatialD_zero, advection_lift, laplacian_lift]
      simp [liftScalar, horizontalResidual]
    · change timeD (liftScalar w) t x +
          advection (liftVelocity a w) (liftScalar w) t x =
          -spatialD 2 0 t x + ν * laplacian (liftScalar w) t x + h t (horizontal x)
      simpa only [timeD_lift, advection_lift, laplacian_lift, spatialD_zero,
        Pi.zero_apply, neg_zero, zero_add, liftScalar] using hw t ht (horizontal x)
  · intro t ht x
    simpa only [divergence_lift, liftScalar] using ha t ht (horizontal x)
  · intro x
    ext i
    fin_cases i <;> simp [liftVelocity, ha0, hw0]

end VelocityDetection
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_BurstCalculus
attribute [-instance] _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets _root_.OAI.VelocityDetection.TailSpace.instCompleteSpaceSubtypeProdZeroAtInftyContinuousMapCoordRealAEEqFunVolumeMemAddSubgroupLpOfNatENNRealSubmoduleCompatible
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.BurstCalculus
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators
variable {n : ℕ}

theorem spatialD_time_mul (i : Fin n) (b : ℝ → ℝ) (f : ScalarField n) :
    spatialD i (fun t X => b t*f t X) = fun t X => b t*spatialD i f t X := by
  funext t X
  exact deriv_const_mul_field (b t)

theorem advection_time_mul (a : VectorField n) (b : ℝ → ℝ) (f : ScalarField n) :
    advection a (fun t X => b t*f t X) = fun t X => b t*advection a f t X := by
  funext t X
  simp only [advection,spatialD_time_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem laplacian_time_mul (b : ℝ → ℝ) (f : ScalarField n) :
    laplacian (fun t X => b t*f t X) = fun t X => b t*laplacian f t X := by
  funext t X
  simp only [laplacian,spatialD_time_mul,Finset.mul_sum]

theorem divergence_time_smul (b τ : ℝ → ℝ) (a : VectorField n) (t : ℝ) (X : Coord n) :
    divergence (fun s Y => b s • a (τ s) Y) t X = b t*divergence a (τ t) X := by
  simp only [divergence,Pi.smul_apply,smul_eq_mul,spatialD_time_mul,Finset.mul_sum]
  rfl

end VelocityDetection.BurstCalculus
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_StacksLookup
attribute [-instance] _root_.OAI.VelocityDetection.History.instFintypeActive
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.Stacks
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
variable {N b : ℕ} (hb : 0 < b) (table : Fin N → Fin b → Option (Rule (Fin N) b))

theorem next_eq_of_lookup {c : Configuration (Fin N)} {r : Rule (Fin N) b}
    (h : lookup hb table c = some r) : next hb table c = applyRule r c := by
  simp only [next, h, Option.elim_some]

theorem next_eq_of_none {c : Configuration (Fin N)} (h : lookup hb table c = none) :
    next hb table c = c := by simp only [next, h, Option.elim_none]

end VelocityDetection.Stacks
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_SpatialDTranslate
attribute [-instance] _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets _root_.OAI.VelocityDetection.TailSpace.instCompleteSpaceSubtypeProdZeroAtInftyContinuousMapCoordRealAEEqFunVolumeMemAddSubgroupLpOfNatENNRealSubmoduleCompatible
attribute [-simp] _root_.OAI.VelocityDetection.Cylinder.join_split _root_.OAI.VelocityDetection.HeatKernels.integral_kernel _root_.OAI.VelocityDetection.HeatKernels.integral_normal _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.entry_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.TailSpace.Jets.glue_value _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_add _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.heat_zero _root_.OAI.VelocityDetection.TailSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.TailSpace.Jets.norm_translate _root_.OAI.VelocityDetection.TailSpace.Jets.productL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrictL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_entry _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_product _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_restrict _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_add _root_.OAI.VelocityDetection.TailSpace.Jets.translate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.translate_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_zero _root_.OAI.VelocityDetection.TailSpace.Jets.value_add _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSupportedCurve _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.TailSpace.Jets.value_product _root_.OAI.VelocityDetection.TailSpace.Jets.value_smul _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.TailSpace.eval_apply _root_.OAI.VelocityDetection.TailSpace.mul_apply _root_.OAI.VelocityDetection.TailSpace.norm_translate _root_.OAI.VelocityDetection.TailSpace.ofCompact_apply _root_.OAI.VelocityDetection.TailSpace.toC0_apply _root_.OAI.VelocityDetection.TailSpace.toL1_apply _root_.OAI.VelocityDetection.TailSpace.translate_add _root_.OAI.VelocityDetection.TailSpace.translate_apply _root_.OAI.VelocityDetection.TailSpace.translate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection
open scoped BigOperators Topology ContDiff
open Set Function Filter

theorem spatialD_translate {n : ℕ} (i : Fin n) (q : ScalarField n) (c : ℝ → Coord n) :
    spatialD i (fun t X => q t (X - c t)) = fun t X => spatialD i q t (X - c t) := by
  funext t X
  have h (s : ℝ) : update X i s - c t = update (X - c t) i (s - c t i) := by
    ext j
    by_cases hj : j = i
    · subst j; simp
    · simp [update_of_ne hj]
  simp only [spatialD, h]
  exact deriv_comp_sub_const (fun r => q t (update (X - c t) i r)) (c t i) (X i)

theorem laplacian_translate {n : ℕ} (q : ScalarField n) (c : ℝ → Coord n) (t : ℝ)
    (X : Coord n) :
    laplacian (fun t X => q t (X - c t)) t X = laplacian q t (X - c t) := by
  simp only [laplacian, spatialD_translate]

end VelocityDetection
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_SpatialCalculus
attribute [-instance] _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets _root_.OAI.VelocityDetection.TailSpace.instCompleteSpaceSubtypeProdZeroAtInftyContinuousMapCoordRealAEEqFunVolumeMemAddSubgroupLpOfNatENNRealSubmoduleCompatible
attribute [-simp] _root_.OAI.VelocityDetection.Cylinder.join_split _root_.OAI.VelocityDetection.HeatKernels.integral_kernel _root_.OAI.VelocityDetection.HeatKernels.integral_normal _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.entry_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.TailSpace.Jets.glue_value _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_add _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.heat_zero _root_.OAI.VelocityDetection.TailSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.TailSpace.Jets.norm_translate _root_.OAI.VelocityDetection.TailSpace.Jets.productL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrictL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_entry _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_product _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_restrict _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_add _root_.OAI.VelocityDetection.TailSpace.Jets.translate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.translate_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_zero _root_.OAI.VelocityDetection.TailSpace.Jets.value_add _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSupportedCurve _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.TailSpace.Jets.value_product _root_.OAI.VelocityDetection.TailSpace.Jets.value_smul _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.TailSpace.eval_apply _root_.OAI.VelocityDetection.TailSpace.mul_apply _root_.OAI.VelocityDetection.TailSpace.norm_translate _root_.OAI.VelocityDetection.TailSpace.ofCompact_apply _root_.OAI.VelocityDetection.TailSpace.toC0_apply _root_.OAI.VelocityDetection.TailSpace.toL1_apply _root_.OAI.VelocityDetection.TailSpace.translate_add _root_.OAI.VelocityDetection.TailSpace.translate_apply _root_.OAI.VelocityDetection.TailSpace.translate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.SpatialCalculus
open scoped BigOperators Topology ContDiff
open Set Function Filter
open MeasureTheory

theorem contDiff_partialD {n : ℕ} (i : Fin n) {f : Coord n → ℝ}
    (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (partialD i f) := by
  have heq : partialD i f = fun X => fderiv ℝ f X (Pi.single i 1) :=
    funext (partialD_eq_fderiv i (hf.differentiable (by norm_num)))
  rw [heq]
  exact (hf.fderiv_right (show (1 : ℕ∞ω) + 1 ≤ 2 by norm_num)).clm_apply contDiff_const

theorem partialD_mul {n : ℕ} (i : Fin n) {f g : Coord n → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (X : Coord n) :
    partialD i (fun Y => f Y * g Y) X = partialD i f X * g X + f X * partialD i g X := by
  change partialD i (f * g) X = _
  simp only [partialD_eq_fderiv i (hf.mul hg), partialD_eq_fderiv i hf,
    partialD_eq_fderiv i hg]
  change fderiv ℝ (f * g) X (Pi.single i 1) = _
  rw [fderiv_mul (hf X) (hg X)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

end VelocityDetection.SpatialCalculus
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_SpatialCalculusPartialDComm
attribute [-instance] _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets _root_.OAI.VelocityDetection.TailSpace.instCompleteSpaceSubtypeProdZeroAtInftyContinuousMapCoordRealAEEqFunVolumeMemAddSubgroupLpOfNatENNRealSubmoduleCompatible
attribute [-simp] _root_.OAI.VelocityDetection.Cylinder.join_split _root_.OAI.VelocityDetection.HeatKernels.integral_kernel _root_.OAI.VelocityDetection.HeatKernels.integral_normal _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.entry_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.TailSpace.Jets.glue_value _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_add _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.heat_zero _root_.OAI.VelocityDetection.TailSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.TailSpace.Jets.norm_translate _root_.OAI.VelocityDetection.TailSpace.Jets.productL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrictL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_entry _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_product _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_restrict _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_add _root_.OAI.VelocityDetection.TailSpace.Jets.translate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.translate_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_zero _root_.OAI.VelocityDetection.TailSpace.Jets.value_add _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSupportedCurve _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.TailSpace.Jets.value_product _root_.OAI.VelocityDetection.TailSpace.Jets.value_smul _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.TailSpace.eval_apply _root_.OAI.VelocityDetection.TailSpace.mul_apply _root_.OAI.VelocityDetection.TailSpace.norm_translate _root_.OAI.VelocityDetection.TailSpace.ofCompact_apply _root_.OAI.VelocityDetection.TailSpace.toC0_apply _root_.OAI.VelocityDetection.TailSpace.toL1_apply _root_.OAI.VelocityDetection.TailSpace.translate_add _root_.OAI.VelocityDetection.TailSpace.translate_apply _root_.OAI.VelocityDetection.TailSpace.translate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.SpatialCalculus
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff

theorem partialD_comm {n : ℕ} {f : Coord n → ℝ} (hf : ContDiff ℝ 2 f)
    (i j : Fin n) (X : Coord n) :
    partialD i (partialD j f) X = partialD j (partialD i f) X := by
  have heq (k : Fin n) : partialD k f = fun Y => fderiv ℝ f Y (Pi.single k 1) :=
    funext (partialD_eq_fderiv k (hf.differentiable (by norm_num)))
  have hd : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (show (1 : ℕ∞ω) + 1 ≤ 2 by norm_num)).differentiable (by norm_num)
  have hij (a b : Fin n) : partialD a (partialD b f) X =
      fderiv ℝ (fderiv ℝ f) X (Pi.single a 1) (Pi.single b 1) := by
    rw [partialD_eq_fderiv a ((contDiff_partialD b hf).differentiable (by norm_num)), heq b]
    rw [fderiv_clm_apply (hd X) (differentiableAt_const _)]
    simp
  rw [hij, hij]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by norm_num [minSmoothness])).eq _ _

theorem partialD_neg {n : ℕ} (i : Fin n) (f : Coord n → ℝ) (X : Coord n) :
    partialD i (-f) X = -partialD i f X := by
  simp [partialD, spatialD]

theorem divergence_rotatedGradient {ψ : Coord 2 → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (X : Coord 2) :
    divergence (fun _ => rotatedGradient ψ) 0 X = 0 := by
  simp only [divergence, Fin.sum_univ_two, rotatedGradient, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  change partialD 0 (partialD 1 ψ) X + partialD 1 (-partialD 0 ψ) X = 0
  rw [partialD_neg, partialD_comm hψ 0 1]
  ring

end VelocityDetection.SpatialCalculus
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_TranslationGates
attribute [-instance] _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets _root_.OAI.VelocityDetection.TailSpace.instCompleteSpaceSubtypeProdZeroAtInftyContinuousMapCoordRealAEEqFunVolumeMemAddSubgroupLpOfNatENNRealSubmoduleCompatible
attribute [-simp] _root_.OAI.VelocityDetection.Cylinder.join_split _root_.OAI.VelocityDetection.Effective.Recipe.eval_step _root_.OAI.VelocityDetection.Effective.Recipe.eval_window _root_.OAI.VelocityDetection.HeatKernels.integral_kernel _root_.OAI.VelocityDetection.HeatKernels.integral_normal _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.entry_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.TailSpace.Jets.glue_value _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_add _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.heat_zero _root_.OAI.VelocityDetection.TailSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.TailSpace.Jets.norm_translate _root_.OAI.VelocityDetection.TailSpace.Jets.productL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrictL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_entry _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_product _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_restrict _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_add _root_.OAI.VelocityDetection.TailSpace.Jets.translate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.translate_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_zero _root_.OAI.VelocityDetection.TailSpace.Jets.value_add _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSupportedCurve _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.TailSpace.Jets.value_product _root_.OAI.VelocityDetection.TailSpace.Jets.value_smul _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.TailSpace.eval_apply _root_.OAI.VelocityDetection.TailSpace.mul_apply _root_.OAI.VelocityDetection.TailSpace.norm_translate _root_.OAI.VelocityDetection.TailSpace.ofCompact_apply _root_.OAI.VelocityDetection.TailSpace.toC0_apply _root_.OAI.VelocityDetection.TailSpace.toL1_apply _root_.OAI.VelocityDetection.TailSpace.translate_add _root_.OAI.VelocityDetection.TailSpace.translate_apply _root_.OAI.VelocityDetection.TailSpace.translate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.TranslationGates
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open SmoothProfiles SpatialCalculus

theorem window_one {s : ℝ} (hs : |s| ≤ 2) : window s = 1 := by
  have hs' := abs_le.mp hs
  simp [window, Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ s + 3 by linarith),
    Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 3 - s by linarith)]

theorem windowD_zero_inside {s : ℝ} (hs : |s| ≤ 2) : windowD s = 0 := by
  have hs' := abs_le.mp hs
  simp [windowD, pulse_zero_of_one_le (show (1 : ℝ) ≤ s + 3 by linarith),
    pulse_zero_of_one_le (show (1 : ℝ) ≤ 3 - s by linarith)]

theorem divergence_field (R : ℝ) (c G X : Coord 2) :
    divergence (fun _ => field R c G) 0 X = 0 :=
  divergence_rotatedGradient (contDiff_infty.mp (contDiff_potential R c G) 2) X

theorem field_eq_velocity {R : ℝ} (hR : 0 < R) (c G X : Coord 2)
    (hX : ∀ i, |X i - c i| ≤ 2 * R) : field R c G X = G := by
  have hb (i : Fin 2) : |(X i - c i) / R| ≤ 2 := by
    rw [abs_div, abs_of_pos hR, div_le_iff₀ hR]
    exact hX i
  ext i
  fin_cases i
  · simp [field, rotatedGradient, potential_partial_one, window_one (hb 0),
      window_one (hb 1), windowD_zero_inside (hb 1)]
  · simp [field, rotatedGradient, potential_partial_zero, window_one (hb 0),
      window_one (hb 1), windowD_zero_inside (hb 0)]

theorem otherGate_zero {R : ℝ} (hR : 0 < R) (c d G X : Coord 2)
    (hsep : ∃ i, 16 * R ≤ |c i - d i|)
    (hnear : ∀ i, |X i - c i| ≤ R) : field R d G X = 0 := by
  apply field_zero_outside hR
  obtain ⟨i, hi⟩ := hsep
  refine ⟨i, ?_⟩
  have htri : |c i - d i| ≤ |X i - c i| + |X i - d i| := by
    calc
      |c i - d i| ≤ |c i - X i| + |X i - d i| := abs_sub_le _ _ _
      _ = _ := by rw [abs_sub_comm (c i) (X i)]
  linarith [hnear i]

theorem array_plateau {ι : Type*} {s : Finset ι} {R : ℝ} (hR : 0 < R)
    (c G : ι → Coord 2) (hsep : ∀ k ∈ s, ∀ l ∈ s, k ≠ l →
      ∃ i, 16 * R ≤ |c k i - c l i|) {k : ι} (hk : k ∈ s) (X : Coord 2)
    (hnear : ∀ i, |X i - c k i| ≤ R) : array s R c G X = G k := by
  classical
  unfold array
  rw [Finset.sum_eq_single k]
  · exact field_eq_velocity hR (c k) (G k) X (fun i => (hnear i).trans (by linarith))
  · intro l hl hlk
    exact otherGate_zero hR (c k) (c l) (G l) X (hsep k hk l hl hlk.symm) hnear
  · exact fun h => False.elim (h hk)

end VelocityDetection.TranslationGates
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_CenterPaths
attribute [-simp] _root_.OAI.VelocityDetection.Effective.Recipe.eval_center _root_.OAI.VelocityDetection.Effective.Recipe.eval_theta
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.CenterPaths
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open SmoothProfiles

theorem center_first_slot {a T S S' σ t : ℝ} (k l : ℕ)
    (ht : 3 * (t - a) / T ≤ 1) :
    center a T S S' σ k l t 0 = S * k := by
  have h1 : theta a T 1 t = 0 := ramp_zero (by norm_num only [Nat.cast_ofNat, Nat.cast_zero] <;> linarith)
  simp [center, h1]

theorem center_second_slot {a T S S' σ t : ℝ} (k l : ℕ)
    (ht : 1 ≤ 3 * (t - a) / T) (ht' : 3 * (t - a) / T ≤ 2) :
    center a T S S' σ k l t 1 = privateRow S k := by
  have h0 : theta a T 0 t = 1 := ramp_one (by norm_num only [Nat.cast_ofNat, Nat.cast_zero] <;> linarith)
  have h2 : theta a T 2 t = 0 := ramp_zero (by norm_num only [Nat.cast_ofNat, Nat.cast_zero] <;> linarith)
  simp [center, h0, h2]

theorem center_third_slot {a T S S' σ t : ℝ} (k l : ℕ)
    (ht : 2 ≤ 3 * (t - a) / T) :
    center a T S S' σ k l t 0 = S' * l := by
  have h1 : theta a T 1 t = 1 := ramp_one (by norm_num only [Nat.cast_ofNat, Nat.cast_zero] <;> linarith)
  simp [center, h1]

theorem nat_gap {k l : ℕ} (hkl : k ≠ l) : (1 : ℝ) ≤ |(k : ℝ) - l| := by
  rcases lt_or_gt_of_ne hkl with h | h
  · have h' : (k : ℝ) + 1 ≤ l := by exact_mod_cast Nat.succ_le_of_lt h
    exact le_abs.mpr (Or.inr (by linarith))
  · have h' : (l : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt h
    exact le_abs.mpr (Or.inl (by linarith))

theorem scaled_nat_gap {S : ℝ} (hS : 0 ≤ S) {k l : ℕ} (hkl : k ≠ l) :
    S ≤ |S * k - S * l| := by
  rw [← mul_sub, abs_mul, abs_of_nonneg hS]
  simpa using mul_le_mul_of_nonneg_left (nat_gap hkl) hS

theorem separated {S S' : ℝ} (hS : 0 ≤ S) (hSS : S ≤ S')
    (a T σ τ t : ℝ) {k l k' l' : ℕ} (hkl : k ≠ l) (hkl' : k' ≠ l') :
    ∃ i : Fin 2, S ≤ |center a T S S' σ k k' t i - center a T S S' τ l l' t i| := by
  by_cases h1 : 3 * (t - a) / T ≤ 1
  · refine ⟨0, ?_⟩
    rw [center_first_slot k k' h1, center_first_slot l l' h1]
    exact scaled_nat_gap hS hkl
  · by_cases h2 : 3 * (t - a) / T ≤ 2
    · refine ⟨1, ?_⟩
      rw [center_second_slot k k' (by linarith) h2,
        center_second_slot l l' (by linarith) h2]
      have hrow : privateRow S k - privateRow S l = -(S * k - S * l) := by
        dsimp [privateRow]
        ring
      rw [hrow, abs_neg]
      exact scaled_nat_gap hS hkl
    · refine ⟨0, ?_⟩
      rw [center_third_slot k k' (by linarith), center_third_slot l l' (by linarith)]
      exact hSS.trans (scaled_nat_gap (hS.trans hSS) hkl')

end VelocityDetection.CenterPaths
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_SpatialSlices
attribute [-instance] _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets _root_.OAI.VelocityDetection.TailSpace.instCompleteSpaceSubtypeProdZeroAtInftyContinuousMapCoordRealAEEqFunVolumeMemAddSubgroupLpOfNatENNRealSubmoduleCompatible
attribute [-simp] _root_.OAI.VelocityDetection.Cylinder.join_split _root_.OAI.VelocityDetection.HeatKernels.integral_kernel _root_.OAI.VelocityDetection.HeatKernels.integral_normal _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.entry_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.TailSpace.Jets.glue_value _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_add _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.heat_zero _root_.OAI.VelocityDetection.TailSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.TailSpace.Jets.norm_translate _root_.OAI.VelocityDetection.TailSpace.Jets.productL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrictL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_entry _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_product _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_restrict _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_add _root_.OAI.VelocityDetection.TailSpace.Jets.translate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.translate_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_zero _root_.OAI.VelocityDetection.TailSpace.Jets.value_add _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSupportedCurve _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.TailSpace.Jets.value_product _root_.OAI.VelocityDetection.TailSpace.Jets.value_smul _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.TailSpace.eval_apply _root_.OAI.VelocityDetection.TailSpace.mul_apply _root_.OAI.VelocityDetection.TailSpace.norm_translate _root_.OAI.VelocityDetection.TailSpace.ofCompact_apply _root_.OAI.VelocityDetection.TailSpace.toC0_apply _root_.OAI.VelocityDetection.TailSpace.toL1_apply _root_.OAI.VelocityDetection.TailSpace.translate_add _root_.OAI.VelocityDetection.TailSpace.translate_apply _root_.OAI.VelocityDetection.TailSpace.translate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.SpatialCalculus
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators

theorem contDiff_slice {n : ℕ} {v : VectorField n}
    (hv : ContDiff ℝ ∞ (fun q : ℝ × Coord n => v q.1 q.2)) (t : ℝ) :
    ContDiff ℝ ∞ (v t) :=
  hv.comp (show ContDiff ℝ ∞ (fun X : Coord n => (t, X)) from
    contDiff_const.prodMk contDiff_id)

theorem partialD_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Coord n → ℝ)
    (hf : ∀ k ∈ s, Differentiable ℝ (f k)) (i : Fin n) (X : Coord n) :
    partialD i (fun Y => ∑ k ∈ s, f k Y) X = ∑ k ∈ s, partialD i (f k) X := by
  rw [partialD_eq_fderiv i (by fun_prop (disch := aesop)), fderiv_fun_sum]
  · simp only [sum_apply]
    exact Finset.sum_congr rfl (fun k hk => (partialD_eq_fderiv i (hf k hk) X).symm)
  · exact fun k hk => hf k hk X

theorem divergence_sum {ι : Type*} (s : Finset ι) (v : ι → VectorField 2)
    (hv : ∀ k ∈ s, ∀ t, ContDiff ℝ ∞ (v k t)) (t : ℝ) (X : Coord 2) :
    divergence (fun t X => ∑ k ∈ s, v k t X) t X = ∑ k ∈ s, divergence (v k) t X := by
  simp only [divergence]
  have h (i : Fin 2) : spatialD i (fun t X => (∑ k ∈ s, v k t X) i) t X =
      ∑ k ∈ s, spatialD i (fun t X => v k t X i) t X := by
    simp only [Finset.sum_apply]
    exact partialD_sum s (fun k X => v k t X i)
      (fun k hk => ((contDiff_apply ℝ ℝ i).comp (hv k hk t)).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) i X
  simp_rw [h]
  exact Finset.sum_comm

end VelocityDetection.SpatialCalculus
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_JointCalculus
attribute [-instance] _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets _root_.OAI.VelocityDetection.TailSpace.instCompleteSpaceSubtypeProdZeroAtInftyContinuousMapCoordRealAEEqFunVolumeMemAddSubgroupLpOfNatENNRealSubmoduleCompatible
attribute [-simp] _root_.OAI.VelocityDetection.Cylinder.join_split _root_.OAI.VelocityDetection.HeatKernels.integral_kernel _root_.OAI.VelocityDetection.HeatKernels.integral_normal _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.entry_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.TailSpace.Jets.glue_value _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_add _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.heat_zero _root_.OAI.VelocityDetection.TailSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.TailSpace.Jets.norm_translate _root_.OAI.VelocityDetection.TailSpace.Jets.productL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrictL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_entry _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_product _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_restrict _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_add _root_.OAI.VelocityDetection.TailSpace.Jets.translate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.translate_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_zero _root_.OAI.VelocityDetection.TailSpace.Jets.value_add _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSupportedCurve _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.TailSpace.Jets.value_product _root_.OAI.VelocityDetection.TailSpace.Jets.value_smul _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.TailSpace.eval_apply _root_.OAI.VelocityDetection.TailSpace.mul_apply _root_.OAI.VelocityDetection.TailSpace.norm_translate _root_.OAI.VelocityDetection.TailSpace.ofCompact_apply _root_.OAI.VelocityDetection.TailSpace.toC0_apply _root_.OAI.VelocityDetection.TailSpace.toL1_apply _root_.OAI.VelocityDetection.TailSpace.translate_add _root_.OAI.VelocityDetection.TailSpace.translate_apply _root_.OAI.VelocityDetection.TailSpace.translate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.JointCalculus
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem timeD_eq {n : ℕ} {f : ScalarField n}
    (hf : ContDiff ℝ ∞ (uncurry f)) {t : ℝ} (ht : 0 ≤ t) (X : Coord n) :
    timeD f t X = dAlong (1, 0) (uncurry f) (t, X) := by
  have hline : HasDerivAt (fun s => f s X) (dAlong (1, 0) (uncurry f) (t, X)) t := by
    simpa only [comp_def, dAlong, uncurry_apply_pair, id_eq] using
      ((hf.differentiable (by simp) (t, X)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t X)))
  exact hline.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)

theorem residual_eq_horizontalResidual (ν : ℝ) {a : VectorField 2}
    (ha : ContDiff ℝ ∞ (uncurry a)) {t : ℝ} (ht : 0 ≤ t) (X : Coord 2) :
    residual ν (uncurry a) (t, X) = horizontalResidual ν a t X := by
  ext i
  have h (j : Fin 2) : ContDiff ℝ ∞ (uncurry (fun t X => a t X j)) :=
    (contDiff_apply ℝ ℝ j).comp ha
  have heq (j : Fin 2) : uncurry (spatialD j (fun t X => a t X i)) =
      dAlong (0, Pi.single j 1) (fun p => a p.1 p.2 i) :=
    funext fun q => spatialD_eq (h i) j q.1 q.2
  have hs (j : Fin 2) : ContDiff ℝ ∞ (uncurry (spatialD j (fun t X => a t X i))) := by
    rw [heq]; exact contDiff_dAlong _ (h i)
  simp only [horizontalResidual, advection, laplacian, Fin.sum_univ_two,
    timeD_eq (h i) ht, spatialD_eq (h i), spatialD_eq (hs 0), spatialD_eq (hs 1), heq,
    residual]
  rw [show uncurry (fun s y => a s y i) = (fun p : ℝ × Coord 2 => a p.1 p.2 i) from rfl]
  rw [show uncurry a = (fun p : ℝ × Coord 2 => a p.1 p.2) from rfl]
  ring

theorem eventuallyEq_residual (ν : ℝ) {a b : ℝ × Coord 2 → Coord 2} {q : ℝ × Coord 2}
    (h : a =ᶠ[𝓝 q] b) : residual ν a =ᶠ[𝓝 q] residual ν b := by
  have hi (i : Fin 2) : (fun p => a p i) =ᶠ[𝓝 q] (fun p => b p i) :=
    h.mono (fun _ h => congrFun h i)
  have ht (i : Fin 2) := eventuallyEq_dAlong (1, 0) (hi i)
  have hx (i j : Fin 2) := eventuallyEq_dAlong (0, Pi.single j 1) (hi i)
  have hxx (i j : Fin 2) := eventuallyEq_dAlong (0, Pi.single j 1) (hx i j)
  have hh (i : Fin 2) : (fun p => residual ν a p i) =ᶠ[𝓝 q] (fun p => residual ν b p i) :=
    ((ht i).add ((hi 0).mul (hx i 0)) |>.add ((hi 1).mul (hx i 1))).sub
      (EventuallyEq.rfl.mul ((hxx i 0).add (hxx i 1)))
  filter_upwards [hh 0, hh 1] with p hp0 hp1
  ext i
  fin_cases i
  · exact hp0
  · exact hp1

end VelocityDetection.JointCalculus
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_CylinderEnergy
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.Cylinder
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty

theorem energy_gronwall_zero {F F' : ℝ → ℝ} {C T : ℝ} (hT : 0 ≤ T)
    (hc : ContinuousOn F (Icc 0 T))
    (hder : ∀ t ∈ Ioo 0 T, HasDerivAt F (F' t) t)
    (hb : ∀ t ∈ Ioo 0 T, F' t ≤ C * F t) (h0 : F 0 = 0)
    (hn : ∀ t ∈ Icc 0 T, 0 ≤ F t) : ∀ t ∈ Icc 0 T, F t = 0 := by
  let G : ℝ → ℝ := fun t => Real.exp (-C * t) * F t
  have hd (t : ℝ) (ht : t ∈ Ioo 0 T) :
      HasDerivAt G (Real.exp (-C*t) * (F' t - C * F t)) t := by
    apply (((hasDerivAt_id t).const_mul (-C)).exp.mul (hder t ht)).congr_deriv
    dsimp only [id]
    ring
  have hG : AntitoneOn G (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hc
    · intro t ht
      rw [interior_Icc] at ht
      exact (hd t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hd t ht).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hb t ht))
  intro t ht
  have hle := hG (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl, hT⟩) ht ht.1
  have hG0 : G 0 = 0 := by simp [G, h0]
  rw [hG0] at hle
  have hf : F t ≤ 0 := by
    change Real.exp (-C*t) * F t ≤ 0 at hle
    nlinarith only [hle, Real.exp_pos (-C*t)]
  exact le_antisymm hf (hn t ht)

end VelocityDetection.Cylinder
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_TapeCodes
attribute [-instance] _root_.OAI.VelocityDetection.History.instFintypeActive
attribute [-simp] _root_.OAI.VelocityDetection.Effective.ArrayRecipe.eval_path _root_.OAI.VelocityDetection.Effective.ArrayRecipe.eval_sign _root_.OAI.VelocityDetection.Effective.ChartRecipe.cast_radius _root_.OAI.VelocityDetection.Effective.ChartRecipe.cast_scale _root_.OAI.VelocityDetection.Effective.ChartRecipe.cast_targetHeight _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_clock _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_duration _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_initial _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_localTime _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_path _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_weight _root_.OAI.VelocityDetection.History.config_activeOf _root_.OAI.VelocityDetection.History.next_tape _root_.OAI.VelocityDetection.History.orbit_succ _root_.OAI.VelocityDetection.History.orbit_tape _root_.OAI.VelocityDetection.History.orbit_zero _root_.OAI.VelocityDetection.HistoryRouting.abs_sign _root_.OAI.VelocityDetection.Prelude.applyRule_embed _root_.OAI.VelocityDetection.Prelude.table_cast _root_.OAI.VelocityDetection.Prelude.table_last
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.TapeCodes
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
open Turing Stacks
variable {b N : ℕ} [NeZero b] [NeZero N]

theorem half_head_tail (w : ListBlank (Fin b)) :
    half w = w.head.val + b * half w.tail := by
  conv_lhs => rw [← ListBlank.cons_head_tail w, half_cons]

omit [NeZero N] in
theorem apply_rule (q q' : Fin N) (T : Tape (Fin b)) (s : TM0.Stmt (Fin b)) :
    Stacks.applyRule (rule T.head q' s) (tape q T) =
      tape q' (match s with | .move d => T.move d | .write a => T.write a) := by
  cases T with | mk a L R =>
    have hd : (a.val + b * half R) / b = half R := by
      rw [Nat.add_mul_div_left _ _ (NeZero.pos b), Nat.div_eq_of_lt a.isLt, zero_add]
    cases s with
    | move d =>
      cases d
      · simp only [rule, Stacks.applyRule, Stacks.update, tape, Tape.right₀, Tape.move,
          half_cons, half_mod, half_div, hd]
        congr 1
        ring
      · simp only [rule, Stacks.applyRule, Stacks.update, tape, Tape.right₀, Tape.move,
          half_cons, hd]
        congr 1
        · omega
        · exact half_head_tail R
    | write a' =>
      simp only [rule, Stacks.applyRule, Stacks.update, Stacks.replace_digit,
        tape, Tape.right₀, Tape.write, half_cons, hd]
      congr 1
      omega

theorem lookup_config (M : TM0.Machine (Fin b) (Fin N)) (c : TM0.Cfg (Fin b) (Fin N)) :
    Stacks.lookup (NeZero.pos b) (table M) (config c) = table M c.q c.Tape.head := by
  unfold Stacks.lookup config
  have hh : (⟨(tape c.q c.Tape).rightStack % b, Nat.mod_lt _ (NeZero.pos b)⟩ : Fin b) =
      c.Tape.head := Fin.ext (tape_read c.q c.Tape)
  rw [hh]
  rfl

theorem step_config (M : TM0.Machine (Fin b) (Fin N)) (c : TM0.Cfg (Fin b) (Fin N)) :
    partialStep M (config c) = (TM0.step M c).map config := by
  rw [partialStep, lookup_config]
  cases h : M c.q c.Tape.head with
  | none => simp [table, TM0.step, h]
  | some p =>
    rcases p with ⟨q', s⟩
    simp only [table, TM0.step, h, Option.map_some]
    congr 1
    dsimp only [config]
    cases s <;> exact apply_rule c.q q' c.Tape _

theorem respects (M : TM0.Machine (Fin b) (Fin N)) :
    StateTransition.Respects (TM0.step M) (partialStep M) (fun c d => config c = d) := by
  apply StateTransition.fun_respects.mpr
  intro c
  cases h : TM0.step M c with
  | none =>
    change partialStep M (config c) = none
    rw [step_config, h, Option.map_none]
  | some d =>
    change StateTransition.Reaches₁ (partialStep M) (config c) (config d)
    exact Relation.TransGen.single (by rw [step_config, h]; rfl)

theorem eval_dom_iff (M : TM0.Machine (Fin b) (Fin N)) (w : List (Fin b)) :
    (StateTransition.eval (partialStep M) (initial w)).Dom ↔ (TM0.eval M w).Dom := by
  simpa only [config_init, TM0.eval, Part.map_Dom] using
    (StateTransition.tr_eval_dom (respects M) (a₁ := TM0.init w) rfl)

end VelocityDetection.TapeCodes
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_PeriodicIntegrableSumNormed
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open scoped Topology ContDiff ZeroAtInfty BigOperators

theorem periodic_integrable_sum_normed {α E ι : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] [Fintype ι] {f : ι → α → E}
    (hf : ∀ i, Integrable (f i) μ) : Integrable (fun x => ∑ i, f i x) μ :=
  integrable_finsetSum _ (fun i _ => hf i)

end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_HeatKernelsContDiffKernel
attribute [-instance] _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets _root_.OAI.VelocityDetection.TailSpace.instCompleteSpaceSubtypeProdZeroAtInftyContinuousMapCoordRealAEEqFunVolumeMemAddSubgroupLpOfNatENNRealSubmoduleCompatible
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.HeatKernels
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open ProbabilityTheory SpatialCalculus

theorem contDiff_kernel (ν t : ℝ) : ContDiff ℝ ∞ (kernel ν t) := by
  unfold kernel
  fun_prop

end VelocityDetection.HeatKernels
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_HeatKernelsNormalEqKernel
attribute [-instance] _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets _root_.OAI.VelocityDetection.TailSpace.instCompleteSpaceSubtypeProdZeroAtInftyContinuousMapCoordRealAEEqFunVolumeMemAddSubgroupLpOfNatENNRealSubmoduleCompatible
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.HeatKernels
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
open SpatialCalculus

theorem normal_eq_kernel : normal 2 = kernel (1 / 2) 1 := by
  ext X
  rw [normal_two]
  simp only [kernel]
  congr 1 <;> congr 1 <;> ring

theorem contDiff_normal : ContDiff ℝ ∞ (normal 2) := by
  rw [normal_eq_kernel]
  exact contDiff_kernel _ _

theorem partialD_normal (i : Fin 2) (X : Coord 2) :
    partialD i (normal 2) X = -momentKernel i X := by
  rw [normal_eq_kernel, partialD_kernel]
  simp only [momentKernel, normal_eq_kernel]
  ring_nf

end VelocityDetection.HeatKernels
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_PeriodicJets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.PeriodicSpace.Jets
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open scoped Topology ContDiff ZeroAtInfty BigOperators

theorem contDiff_entry {n a : ℕ} (J : compatibleJets n a) (r k : ℕ)
    (hkr : k + r ≤ a) (w : Fin k → Fin n) :
    ContDiff ℝ r (fun X => realLift (entry J k (by omega) w) X) := by
  induction r generalizing k with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact (realLift (entry J k (by omega) w)).continuous
  | succ r ih =>
    have hka : k < a := by omega
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_hasFDerivAt]
    refine ⟨gradient J.val ⟨k, hka⟩ w, ?_, entry_hasFDerivAt J k hka w⟩
    apply ContDiff.sum
    intro i _
    have hh := ih (k + 1) (by omega) (Fin.cons i w)
    exact hh.smul contDiff_const

theorem contDiff_value {n a : ℕ} (J : compatibleJets n a) : ContDiff ℝ a (value J) :=
  contDiff_entry J a 0 (by omega) Fin.elim0

end VelocityDetection.PeriodicSpace.Jets
end

noncomputable section
namespace VelocityDetection.PeriodicSpace.Jets
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open scoped Topology ContDiff ZeroAtInfty BigOperators

theorem value_average {n a : ℕ} {k : Coord n → ℝ} (hk : Integrable k)
    (s : ℝ) (J : compatibleJets n a) (X : Coord n) :
    value (average k s J) X = ∫ Y, k Y * value J (X + s • Y) := by
  have hh := (evaluate (a := a) X).integral_comp_comm (integrable_average hk s J)
  simpa only [evaluate_apply, map_smul, translate_value, smul_eq_mul, average] using hh.symm

end VelocityDetection.PeriodicSpace.Jets
end

noncomputable section
namespace VelocityDetection.PeriodicSpace
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open scoped Topology ContDiff ZeroAtInfty BigOperators

theorem norm_compatible_apply_le {n : ℕ} (v : compatible n) (X : Coord n) :
    ‖realLift v X‖ ≤ ‖v‖ := ContinuousMap.norm_coe_le_norm v (cover X)

end VelocityDetection.PeriodicSpace
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_PeriodicJetsCalculus
attribute [-simp] _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.curve_apply _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.restrict_jets _root_.OAI.VelocityDetection.PeriodicMild.driftKernel_apply _root_.OAI.VelocityDetection.PeriodicMild.extend_lowerCurve _root_.OAI.VelocityDetection.PeriodicMild.lowerCurve_apply _root_.OAI.VelocityDetection.PeriodicMild.shortCurve_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.PeriodicSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrictL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_restrict _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.entry_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.TailSpace.Jets.restrictL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_product _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_restrict _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSupportedCurve
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.PeriodicSpace.Jets
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open scoped Topology ContDiff ZeroAtInfty BigOperators

theorem value_differentiate {n a : ℕ} (i : Fin n) (J : compatibleJets n (a + 1)) :
    value (differentiate i J) = SpatialCalculus.partialD i (value J) := by
  change (fun X => realLift (entry J 1 (by omega) (Fin.snoc Fin.elim0 i)) X) = _
  rw [entry_eq_wordPartial]
  simp [wordPartial, show Fin.snoc (α := fun _ => Fin n) Fin.elim0 i 0 = i by
    change Fin.snoc (α := fun _ => Fin n) Fin.elim0 i (Fin.last 0) = i
    exact Fin.snoc_last _ _]

end VelocityDetection.PeriodicSpace.Jets
end

noncomputable section
namespace VelocityDetection.PeriodicSpace.Jets
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open scoped Topology ContDiff ZeroAtInfty BigOperators
open HeatKernels

theorem continuous_heat {a : ℕ} (ν : ℝ) (J : compatibleJets 2 a) :
    Continuous (fun t : ℝ => heat ν t J) := by
  exact (continuous_average (integrable_normal 2) J).comp
    (Real.continuous_sqrt.comp (continuous_const.mul continuous_id)).neg

end VelocityDetection.PeriodicSpace.Jets
end

noncomputable section
namespace VelocityDetection.PeriodicSpace.Jets
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open scoped Topology ContDiff ZeroAtInfty BigOperators
open SpatialCalculus HeatKernels

theorem norm_value_le {n a : ℕ} (J : compatibleJets n a) (X : Coord n) :
    ‖value J X‖ ≤ ‖J‖ :=
  (norm_compatible_apply_le (entry J 0 (by omega) Fin.elim0) X).trans
    (norm_entry_le J 0 (by omega) Fin.elim0)

theorem hasDerivAt_of_values {n a : ℕ} {F dF : ℝ → compatibleJets n a}
    (hdF : Continuous dF)
    (hder : ∀ t X, HasDerivAt (fun s => value (F s) X) (value (dF t) X) t) (t : ℝ) :
    HasDerivAt F (dF t) t := by
  have heq (s : ℝ) : F s = F 0 + ∫ r in (0 : ℝ)..s, dF r := by
    apply value_injective
    ext X
    change value (F s) X = evaluate X (F 0 + ∫ r in (0 : ℝ)..s, dF r)
    rw [map_add, ← (evaluate X).intervalIntegral_comp_comm (hdF.intervalIntegrable 0 s)]
    have hc : Continuous (fun r => value (dF r) X) := (evaluate X).continuous.comp hdF
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r (_ : r ∈ uIcc (0 : ℝ) s) => hder r X) (hc.intervalIntegrable 0 s)
    simp only [evaluate_apply]
    rw [hh]
    ring
  let := secondCountableTopologyEither_of_left ℝ (compatibleJets n a)
  have hm : StronglyMeasurable dF := Continuous.stronglyMeasurable hdF
  have H := (intervalIntegral.integral_hasDerivAt_right (E := compatibleJets n a)
      (hdF.intervalIntegrable 0 t) hm.stronglyMeasurableAtFilter hdF.continuousAt).const_add (F 0)
  exact H.congr_of_eventuallyEq (Eventually.of_forall heq)

theorem value_directional {n a : ℕ} (v : Coord n) (J : compatibleJets n (a + 1))
    (X : Coord n) : value (directional v J) X = firstGradient (fun i => differentiate i J) X v := by
  change evaluate X (∑ i, v i • differentiate i J) = _
  simp only [map_sum, map_smul, evaluate_apply, firstGradient, sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

end VelocityDetection.PeriodicSpace.Jets
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_PeriodicHeat
attribute [-simp] _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.curve_apply _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.restrict_jets _root_.OAI.VelocityDetection.PeriodicMild.driftKernel_apply _root_.OAI.VelocityDetection.PeriodicMild.extend_lowerCurve _root_.OAI.VelocityDetection.PeriodicMild.lowerCurve_apply _root_.OAI.VelocityDetection.PeriodicMild.shortCurve_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.PeriodicSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrictL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_restrict _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.entry_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.TailSpace.Jets.restrictL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_product _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_restrict _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSupportedCurve
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.PeriodicSpace.Jets
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open scoped Topology ContDiff ZeroAtInfty BigOperators
open SpatialCalculus HeatKernels

theorem hasDerivAt_translate {n a : ℕ} (J : compatibleJets n (a + 1)) (v : Coord n) (s : ℝ) :
    HasDerivAt (fun r : ℝ => translate (r • v) (restrict (Nat.le_succ a) J))
      (translate (s • v) (directional v J)) s := by
  apply hasDerivAt_of_values
    ((continuous_translate (directional v J)).comp (continuous_id.smul continuous_const))
  intro t X
  change HasDerivAt (fun r => value J (X + r • v))
    (value (directional v J) (X + t • v)) t
  rw [value_directional]
  have hh := (hasFDerivAt_value J (X + t • v)).comp_hasDerivAt t
    (((hasDerivAt_id t).smul_const v).const_add X)
  simpa only [one_smul, comp_def, id_eq] using hh

theorem partialD_scaled_value {a : ℕ} (J : compatibleJets 2 (a + 1))
    (X : Coord 2) (s : ℝ) (i : Fin 2) (Y : Coord 2) :
    partialD i (fun Z => value J (X + s • Z)) Y =
      s * value (differentiate i J) (X + s • Y) := by
  have hh (Z : Coord 2) := (hasFDerivAt_value J (X + s • Z)).comp Z
    (((hasFDerivAt_id Z).const_smul s).const_add X)
  simp only [Pi.smul_apply, comp_def, id_eq] at hh
  rw [partialD_eq_fderiv i (fun Z => (hh Z).differentiableAt), (hh Y).fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_smul, firstGradient, sum_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  simp [Pi.single_apply]

theorem integrable_kernel_value {n a : ℕ} {k : Coord n → ℝ} (hk : Integrable k)
    (J : compatibleJets n a) (X : Coord n) (s : ℝ) :
    Integrable (fun Y => k Y * value J (X + s • Y)) := by
  have hs : Continuous (fun Y : Coord n => s • Y) := continuous_id.const_smul s
  have hc : Continuous (fun Y : Coord n => value J (X + s • Y)) :=
    (contDiff_value J).continuous.comp (continuous_const.add hs)
  exact hk.mul_bdd hc.aestronglyMeasurable (Eventually.of_forall (fun Y => norm_value_le J _))

theorem moment_average_eq {a : ℕ} (J : compatibleJets 2 (a + 1)) (s : ℝ) (i : Fin 2) :
    average (momentKernel i) s (restrict (Nat.le_succ a) J) =
      s • average (normal 2) s (differentiate i J) := by
  apply value_injective
  ext X
  simp only [value_average (integrable_momentKernel i), restrict_value, value_smul,
    Pi.smul_apply, smul_eq_mul, value_average (integrable_normal 2)]
  have hu : Differentiable ℝ (fun Y => value J (X + s • Y)) := by
    apply ((contDiff_value J).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).comp
    exact (differentiable_const X).add (differentiable_id.const_smul s)
  have hn : Differentiable ℝ (normal 2) := contDiff_normal.differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  have hd (Y : Coord 2) : fderiv ℝ (normal 2) Y (Pi.single i 1) = -momentKernel i Y := by
    rw [← partialD_eq_fderiv i hn, partialD_normal]
  have hdu (Y : Coord 2) : fderiv ℝ (fun Z => value J (X + s • Z)) Y (Pi.single i 1) =
      s * value (differentiate i J) (X + s • Y) := by
    rw [← partialD_eq_fderiv i hu, partialD_scaled_value]
  have hh := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := normal 2) (g := fun Y => value J (X + s • Y)) (v := Pi.single i 1)
    (by simp only [hd, neg_mul]; exact (integrable_kernel_value (integrable_momentKernel i) J X s).neg)
    (by
      simp only [hdu]
      simpa only [mul_left_comm] using
        (integrable_kernel_value (integrable_normal 2) (differentiate i J) X s).const_mul s)
    (integrable_kernel_value (integrable_normal 2) J X s)
    (fun Y _ => hn Y) (fun Y _ => hu Y)
  simp only [hd, hdu, neg_mul, integral_neg, neg_neg] at hh
  rw [show (fun Y => normal 2 Y * (s * value (differentiate i J) (X + s • Y))) =
    (fun Y => s * (normal 2 Y * value (differentiate i J) (X + s • Y))) by
      ext Y; ring, integral_const_mul] at hh
  exact hh.symm

end VelocityDetection.PeriodicSpace.Jets
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_PeriodicSpaceRestrictLApply
attribute [-simp] _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.curve_apply _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.restrict_jets _root_.OAI.VelocityDetection.PeriodicMild.driftKernel_apply _root_.OAI.VelocityDetection.PeriodicMild.extend_lowerCurve _root_.OAI.VelocityDetection.PeriodicMild.lowerCurve_apply _root_.OAI.VelocityDetection.PeriodicMild.shortCurve_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.PeriodicSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_restrict _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.entry_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.TailSpace.Jets.restrictL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_product _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_restrict _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSupportedCurve
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.PeriodicSpace.Jets
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open scoped Topology ContDiff ZeroAtInfty BigOperators

@[simp] theorem restrict_average {n a b : ℕ} (hab : a ≤ b) {k : Coord n → ℝ}
    (hk : Integrable k) (s : ℝ) (J : compatibleJets n b) :
    restrict hab (average k s J) = average k s (restrict hab J) := by
  apply value_injective
  ext X
  simp only [restrict_value, value_average hk]

@[simp] theorem restrict_heat {a b : ℕ} (hab : a ≤ b) (ν t : ℝ)
    (J : compatibleJets 2 b) : restrict hab (heat ν t J) = heat ν t (restrict hab J) := by
  exact restrict_average hab (HeatKernels.integrable_normal 2) _ J

@[simp] theorem restrict_heatGradient {a b : ℕ} (hab : a ≤ b) (ν t : ℝ)
    (i : Fin 2) (J : compatibleJets 2 b) :
    restrict hab (heatGradient ν t i J) = heatGradient ν t i (restrict hab J) := by
  change restrictL hab ((-(Real.sqrt (2 * ν * t))⁻¹) •
    average (HeatKernels.momentKernel i) (-Real.sqrt (2 * ν * t)) J) = _
  rw [map_smul]
  change _ • restrict hab (average _ _ J) = _
  rw [restrict_average hab (HeatKernels.integrable_momentKernel i)]
  rfl

end VelocityDetection.PeriodicSpace.Jets
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_TimeIntegral
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.TimeIntegral
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {K L : ℝ → ℝ → E}

omit [CompleteSpace E] in
theorem hasDerivAt_parameter (hK : Continuous (uncurry K)) (hL : Continuous (uncurry L))
    (hd : ∀ t r, HasDerivAt (fun s => K s r) (L t r) t) (a b t : ℝ) :
    HasDerivAt (fun s => ∫ r in a..b, K s r) (∫ r in a..b, L t r) t := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_uIcc).exists_bound_of_continuousOn
    (s := Icc (t-1) (t+1) ×ˢ uIcc a b) hL.continuousOn
  apply (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := K) (F' := L) (bound := fun _ => C) (s := Ioo (t-1) (t+1))
      (Ioo_mem_nhds (by linarith) (by linarith))
      (Eventually.of_forall (fun s => (hK.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable))
      ((hK.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b)
      ((hL.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (Eventually.of_forall (fun r hr s hs => hC (s,r) ⟨⟨hs.1.le, hs.2.le⟩, uIoc_subset_uIcc hr⟩))
      intervalIntegrable_const
      (Eventually.of_forall (fun r _ s _ => hd s r))).2

theorem hasDerivAt_diagonal (hK : Continuous (uncurry K)) (hL : Continuous (uncurry L))
    (hd : ∀ t r, HasDerivAt (fun s => K s r) (L t r) t) (a t : ℝ) :
    HasDerivAt (fun s => ∫ r in a..s, K s r)
      ((∫ r in a..t, L t r) + K t t) t := by
  let P : ℝ → ℝ → E := fun s b => ∫ r in a..b, K s r
  let Q : ℝ → ℝ → ℝ →L[ℝ] E := fun s b =>
    (1 : ℝ →L[ℝ] ℝ).smulRight (∫ r in a..b, L s r)
  let R : ℝ → ℝ → ℝ →L[ℝ] E := fun s b => (1 : ℝ →L[ℝ] ℝ).smulRight (K s b)
  have dQ : ∀ s b, HasFDerivAt (fun x => P x b) (Q s b) s := by
    intro s b
    exact (hasDerivAt_parameter hK hL hd a b s).hasFDerivAt
  have dR : ∀ s b, HasFDerivAt (P s) (R s b) b := by
    intro s b
    have hc : Continuous (K s) := hK.comp (continuous_const.prodMk continuous_id)
    exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a b)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).hasFDerivAt
  have cQ : Continuous (uncurry Q) := by
    apply (ContinuousLinearMap.smulRightL ℝ ℝ E 1).continuous.comp
    exact intervalIntegral.continuous_parametric_primitive_of_continuous hL
  have cR : Continuous (uncurry R) :=
    (ContinuousLinearMap.smulRightL ℝ ℝ E 1).continuous.comp hK
  have hh := (hasStrictFDerivAt_uncurry_coprod (f := P) (f₁ := Q) (f₂ := R) (u := (t,t))
    (Eventually.of_forall (fun p => dQ p.1 p.2))
    (Eventually.of_forall (fun p => dR p.1 p.2)) cQ.continuousAt cR.continuousAt).hasFDerivAt
  have hc := hh.comp_hasDerivAt (f := fun s : ℝ => (s,s)) t ((hasDerivAt_id t).prodMk (hasDerivAt_id t))
  change HasDerivAt (fun s => ∫ r in a..s, K s r) (Q t t 1 + R t t 1) t at hc
  simpa only [Q, R, ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul] using hc

end VelocityDetection.TimeIntegral
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_PeriodicSpaceRestrictRestrict
attribute [-simp] _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.curve_apply _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.restrict_jets _root_.OAI.VelocityDetection.PeriodicMild.driftKernel_apply _root_.OAI.VelocityDetection.PeriodicMild.extend_lowerCurve _root_.OAI.VelocityDetection.PeriodicMild.lowerCurve_apply _root_.OAI.VelocityDetection.PeriodicMild.shortCurve_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_restrict
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.PeriodicSpace.Jets
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open scoped Topology ContDiff ZeroAtInfty BigOperators
open HeatKernels SpatialCalculus

@[simp] theorem restrict_differentiate {n a b : ℕ} (hab : a ≤ b) (i : Fin n)
    (J : compatibleJets n (b + 1)) :
    restrict hab (differentiate i J) =
      differentiate i (restrict (Nat.add_le_add_right hab 1) J) := by
  apply value_injective
  simp only [restrict_value, value_differentiate]

theorem heatGradient_restrict {a : ℕ} {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t)
    (i : Fin 2) (J : compatibleJets 2 (a + 1)) :
    heatGradient ν t i (restrict (Nat.le_succ a) J) = heat ν t (differentiate i J) := by
  have hr : Real.sqrt (2 * ν * t) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  change -(Real.sqrt (2 * ν * t))⁻¹ • average (momentKernel i)
    (-Real.sqrt (2 * ν * t)) (restrict (Nat.le_succ a) J) = _
  rw [moment_average_eq, smul_smul]
  simp only [neg_mul_neg, inv_mul_cancel₀ hr, one_smul]
  rfl

private theorem normal_translate_directional {a : ℕ} (J : compatibleJets 2 (a + 1))
    (s : ℝ) (Y : Coord 2) :
    normal 2 Y • translate (s • Y) (directional Y J) =
      ∑ i : Fin 2, momentKernel i Y • translate (s • Y) (differentiate i J) := by
  change normal 2 Y • translateLI (s • Y) (∑ i : Fin 2, Y i • differentiate i J) = _
  rw [map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, smul_smul]
  change (normal 2 Y * Y i) • translate (s • Y) (differentiate i J) = _
  rw [mul_comm]
  rfl

private theorem normalAverageDerivative_integrable {a : ℕ}
    (J : compatibleJets 2 (a + 1)) (r : ℝ) : Integrable (normalAverageDerivative J r) :=
  periodic_integrable_sum_normed (fun i =>
    integrable_average (integrable_momentKernel i) r (differentiate i J))

private theorem norm_normalAverageDerivative {a : ℕ} (J : compatibleJets 2 (a + 1))
    (Y : Coord 2) (r : ℝ) :
    ‖normalAverageDerivative J r Y‖ ≤ (∑ i : Fin 2, ‖momentKernel i Y‖) * ‖J‖ := by
  calc
    ‖normalAverageDerivative J r Y‖ ≤
        ∑ i : Fin 2, ‖momentKernel i Y • translate (r • Y) (differentiate i J)‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin 2, ‖momentKernel i Y‖ * ‖J‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul, norm_translate]
      exact mul_le_mul_of_nonneg_left (norm_differentiate_le i J) (norm_nonneg _)
    _ = _ := (Finset.sum_mul ..).symm

private theorem hasDerivAt_normal_integrand {a : ℕ} (J : compatibleJets 2 (a + 1))
    (Y : Coord 2) (r : ℝ) :
    HasDerivAt (fun s => normal 2 Y • translate (s • Y) (restrict (Nat.le_succ a) J))
      (normalAverageDerivative J r Y) r := by
  have hd := (hasDerivAt_translate J Y r).const_smul (normal 2 Y)
  simp only [normal_translate_directional] at hd
  convert hd using 1
  all_goals try with_reducible_and_instances rfl
  rfl

theorem hasDerivAt_average_normal {a : ℕ} (J : compatibleJets 2 (a + 1)) (s : ℝ) :
    HasDerivAt (fun r => average (normal 2) r (restrict (Nat.le_succ a) J))
      (∑ i : Fin 2, average (momentKernel i) s (differentiate i J)) s := by
  have hB : Integrable (fun Y => (∑ i : Fin 2, ‖momentKernel i Y‖) * ‖J‖) :=
    (periodic_integrable_sum_normed (fun i : Fin 2 => (integrable_momentKernel i).norm)).mul_const ‖J‖
  have hh := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r Y => normal 2 Y • translate (r • Y) (restrict (Nat.le_succ a) J))
    (F' := normalAverageDerivative J) (bound := fun Y => (∑ i : Fin 2, ‖momentKernel i Y‖) * ‖J‖)
    (x₀ := s) (s := univ) (univ_mem : Set.univ ∈ 𝓝 s)
    (Eventually.of_forall (fun r => (integrable_average (a := a) (integrable_normal 2) r (restrict (Nat.le_succ a) J)).aestronglyMeasurable))
    (integrable_average (a := a) (integrable_normal 2) s (restrict (Nat.le_succ a) J)) (normalAverageDerivative_integrable J s).aestronglyMeasurable
    (Eventually.of_forall (fun Y r _ => norm_normalAverageDerivative J Y r)) hB
    (Eventually.of_forall (fun Y r _ => hasDerivAt_normal_integrand J Y r))
  have he : (∫ Y, normalAverageDerivative J s Y) =
      ∑ i : Fin 2, average (momentKernel i) s (differentiate i J) := by
    change (∫ Y, ∑ i : Fin 2, momentKernel i Y • translate (s • Y) (differentiate i J)) = _
    exact integral_finsetSum Finset.univ (fun i _ =>
      integrable_average (a := a) (integrable_momentKernel i) s (differentiate i J))
  rw [he] at hh
  exact hh.2

theorem value_laplaceJet {n a : ℕ} (J : compatibleJets n (a + 2)) (X : Coord n) :
    value (laplaceJet J) X = ∑ i : Fin n, partialD i (partialD i (value J)) X := by
  change evaluate X (∑ i : Fin n, differentiate i (differentiate i J)) = _
  rw [map_sum]
  simp only [evaluate_apply, value_differentiate]

theorem hasDerivAt_average_normal_laplace {a : ℕ}
    (J : compatibleJets 2 (a + 2)) (s : ℝ) :
    HasDerivAt (fun r => average (normal 2) r (restrict (by omega : a ≤ a + 2) J))
      (s • average (normal 2) s (laplaceJet J)) s := by
  have hh := hasDerivAt_average_normal (restrict (Nat.le_succ (a + 1)) J) s
  simp only [restrict_restrict] at hh
  have hi (i : Fin 2) : average (momentKernel i) s
      (differentiate i (restrict (Nat.le_succ (a + 1)) J)) =
      s • average (normal 2) s (differentiate i (differentiate i J)) := by
    rw [← restrict_differentiate (Nat.le_succ a) i J, moment_average_eq]
  simp only [hi] at hh
  have he : (∑ i : Fin 2, s • average (normal 2) s (differentiate i (differentiate i J))) =
      s • average (normal 2) s (laplaceJet J) := by
    change (∑ i : Fin 2, s • averageL (integrable_normal 2) s
      (differentiate i (differentiate i J))) = s • averageL (integrable_normal 2) s _
    rw [laplaceJet, map_sum, Finset.smul_sum]
  simpa only [he] using hh

theorem hasDerivAt_heat {a : ℕ} {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t)
    (J : compatibleJets 2 (a + 2)) :
    HasDerivAt (fun r => heat ν r (restrict (by omega : a ≤ a + 2) J))
      (ν • heat ν t (laplaceJet J)) t := by
  have hpos : 0 < 2 * ν * t := by positivity
  have hr : Real.sqrt (2 * ν * t) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hd : HasDerivAt (fun r : ℝ => -Real.sqrt (2 * ν * r))
      (-(ν / Real.sqrt (2 * ν * t))) t := by
    have hs := ((Real.hasDerivAt_sqrt hpos.ne').comp t
      ((hasDerivAt_id t).const_mul (2 * ν))).neg
    have he : 1 / (2 * Real.sqrt (2 * ν * t)) * (2 * ν * 1) =
        ν / Real.sqrt (2 * ν * t) := by ring
    simp only [he] at hs
    convert hs using 1
    all_goals try with_reducible_and_instances rfl
    rfl
  have hh := (hasDerivAt_average_normal_laplace J (-Real.sqrt (2 * ν * t))).scomp t hd
  have he : -(ν / Real.sqrt (2 * ν * t)) * (-Real.sqrt (2 * ν * t)) = ν := by
    field_simp
  simp only [comp_def, smul_smul, he] at hh
  convert hh using 1 <;> rfl

theorem hasDerivWithinAt_heat_zero {a : ℕ} {ν : ℝ} (hν : 0 < ν)
    (J : compatibleJets 2 (a + 2)) :
    HasDerivWithinAt (fun r => heat ν r (restrict (by omega : a ≤ a + 2) J))
      (ν • laplaceJet J) (Ici (0 : ℝ)) 0 := by
  apply hasDerivWithinAt_Ici_of_tendsto_deriv (E := compatibleJets 2 a)
    (f := fun r => heat ν r (restrict (by omega : a ≤ a + 2) J)) (s := Ioi (0 : ℝ))
  · intro t ht
    exact (hasDerivAt_heat hν ht J).differentiableAt.differentiableWithinAt
  · have hc : Continuous (fun r : ℝ => heat ν r (restrict (by omega : a ≤ a + 2) J)) :=
      continuous_heat (a := a) ν _
    exact hc.continuousWithinAt
  · exact self_mem_nhdsWithin
  · have hc : Continuous (fun r : ℝ => ν • heat ν r (laplaceJet J)) :=
      (continuous_heat (a := a) ν _).const_smul ν
    have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have he : (fun r : ℝ => deriv (fun s => heat ν s (restrict (by omega : a ≤ a + 2) J)) r) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun r => ν • heat ν r (laplaceJet J)) := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact (hasDerivAt_heat hν hr J).deriv
    simpa only [heat_zero] using ht.congr' he.symm

end VelocityDetection.PeriodicSpace.Jets
end

noncomputable section
namespace VelocityDetection.PeriodicSpace.Jets
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open scoped Topology ContDiff ZeroAtInfty BigOperators

theorem heat_of_nonpos {a : ℕ} {ν s : ℝ} (hν : 0 ≤ ν) (hs : s ≤ 0)
    (J : compatibleJets 2 a) : heat ν s J = J := by
  have he : Real.sqrt (2 * ν * s) = 0 := Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) hs)
  simpa only [heat, he, mul_zero, Real.sqrt_zero, neg_zero] using heat_zero ν J

theorem heatExtension_of_nonpos {a : ℕ} {ν s : ℝ} (hν : 0 ≤ ν) (hs : s ≤ 0)
    (J : compatibleJets 2 (a + 2)) :
    heatExtension ν s J = restrict (by omega : a ≤ a + 2) J + s • (ν • laplaceJet J) := by
  rw [heatExtension, heat_of_nonpos hν hs, min_eq_left hs]

theorem continuous_heatExtension {a : ℕ} (ν : ℝ) :
    Continuous (fun p : ℝ × compatibleJets 2 (a + 2) => heatExtension ν p.1 p.2) := by
  have hc : Continuous (fun p : ℝ × compatibleJets 2 (a + 2) =>
      (p.1, restrict (by omega : a ≤ a + 2) p.2)) := by
    have hr := (restrictL (n := 2) (a := a) (b := a + 2) (by omega : a ≤ a + 2)).continuous
    exact continuous_fst.prodMk (hr.comp continuous_snd)
  have hh := (continuous_heat_joint (a := a) ν).comp hc
  have hl : Continuous (fun p : ℝ × compatibleJets 2 (a + 2) => laplaceJet p.2) :=
    (laplaceL 2 a).continuous.comp continuous_snd
  have hm : Continuous (fun p : ℝ × compatibleJets 2 (a + 2) => min p.1 0) :=
    continuous_fst.min continuous_const
  have hg := hh.add (hm.smul (hl.const_smul ν))
  convert hg using 1
  all_goals try with_reducible_and_instances rfl
  rfl

theorem continuous_heatExtension_derivative {a : ℕ} (ν : ℝ) :
    Continuous (fun p : ℝ × compatibleJets 2 (a + 2) => ν • heat ν p.1 (laplaceJet p.2)) := by
  have hc : Continuous (fun p : ℝ × compatibleJets 2 (a + 2) => (p.1, laplaceJet p.2)) :=
    continuous_fst.prodMk ((laplaceL 2 a).continuous.comp continuous_snd)
  have hh := ((continuous_heat_joint (a := a) ν).comp hc).const_smul ν
  convert hh using 1
  all_goals try with_reducible_and_instances rfl
  rfl

theorem hasDerivAt_heatExtension {a : ℕ} {ν : ℝ} (hν : 0 < ν)
    (J : compatibleJets 2 (a + 2)) (s : ℝ) :
    HasDerivAt (fun r => heatExtension ν r J) (ν • heat ν s (laplaceJet J)) s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have he : (fun r => heatExtension ν r J) =ᶠ[𝓝 s]
        (fun r => restrict (by omega : a ≤ a + 2) J + r • (ν • laplaceJet J)) := by
      filter_upwards [Iio_mem_nhds hs] with r hr
      exact heatExtension_of_nonpos hν.le hr.le J
    rw [heat_of_nonpos hν.le hs.le]
    apply HasDerivAt.congr_of_eventuallyEq _ he
    have hh := ((hasDerivAt_id s).smul_const (ν • laplaceJet J)).const_add
      (restrict (by omega : a ≤ a + 2) J)
    simp only [one_smul, id_eq] at hh
    convert hh using 1
  · rw [heat_zero]
    have hl : HasDerivWithinAt (fun r => heatExtension ν r J) (ν • laplaceJet J) (Iic (0 : ℝ)) 0 := by
      have hh : HasDerivAt (fun r : ℝ => restrict (by omega : a ≤ a + 2) J + r • (ν • laplaceJet J))
          (ν • laplaceJet J) 0 := by
        have he := ((hasDerivAt_id (0 : ℝ)).smul_const (ν • laplaceJet J)).const_add
          (restrict (by omega : a ≤ a + 2) J)
        simp only [one_smul, id_eq] at he
        convert he using 1
        all_goals try with_reducible_and_instances rfl
      exact hh.hasDerivWithinAt.congr_of_mem (fun r hr => heatExtension_of_nonpos hν.le hr J) (by simp)
    have hr : HasDerivWithinAt (fun r => heatExtension ν r J) (ν • laplaceJet J) (Ici (0 : ℝ)) 0 :=
      (hasDerivWithinAt_heat_zero hν J).congr_of_mem (fun r hr => heatExtension_of_nonneg ν hr J) (by simp)
    have hh := hl.union hr
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hh
  · have he : (fun r => heatExtension ν r J) =ᶠ[𝓝 s]
        (fun r => heat ν r (restrict (by omega : a ≤ a + 2) J)) := by
      filter_upwards [Ioi_mem_nhds hs] with r hr
      exact heatExtension_of_nonneg ν hr.le J
    exact (hasDerivAt_heat hν hs J).congr_of_eventuallyEq he

theorem extendedDuhamel_eq {a : ℕ} (ν : ℝ) (F : ℝ → compatibleJets 2 (a + 2))
    {t : ℝ} (ht : 0 ≤ t) : extendedDuhamel ν F t = duhamel ν F t := by
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le ht] at hr
  exact heatExtension_of_nonneg ν (sub_nonneg.mpr hr.2) (F r)

theorem hasDerivAt_extendedDuhamel {a : ℕ} {ν : ℝ} (hν : 0 < ν)
    {F : ℝ → compatibleJets 2 (a + 2)} (hF : Continuous F) (t : ℝ) :
    HasDerivAt (extendedDuhamel ν F)
      ((∫ r in (0 : ℝ)..t, ν • heat ν (t-r) (laplaceJet (F r))) +
        restrict (by omega : a ≤ a + 2) (F t)) t := by
  have hc : Continuous (fun p : ℝ × ℝ => (p.1-p.2, F p.2)) :=
    (continuous_fst.sub continuous_snd).prodMk (hF.comp continuous_snd)
  have hK := (continuous_heatExtension (a := a) ν).comp hc
  have hL := (continuous_heatExtension_derivative (a := a) ν).comp hc
  have hd (s r : ℝ) : HasDerivAt (fun t => heatExtension ν (t-r) (F r))
      (ν • heat ν (s-r) (laplaceJet (F r))) s := by
    have hh := (hasDerivAt_heatExtension hν (F r) (s-r)).scomp s ((hasDerivAt_id s).sub_const r)
    simpa only [one_smul, comp_def, id_eq] using hh
  have hh := TimeIntegral.hasDerivAt_diagonal
    (K := fun s r => heatExtension ν (s-r) (F r))
    (L := fun s r => ν • heat ν (s-r) (laplaceJet (F r))) hK hL hd 0 t
  simp only [sub_self, heatExtension_of_nonneg ν le_rfl, heat_zero] at hh
  convert hh using 1
  all_goals try with_reducible_and_instances rfl
  rfl

theorem hasDerivWithinAt_duhamel {a : ℕ} {ν : ℝ} (hν : 0 < ν)
    {F : ℝ → compatibleJets 2 (a + 2)} (hF : Continuous F) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (duhamel ν F)
      ((∫ r in (0 : ℝ)..t, ν • heat ν (t-r) (laplaceJet (F r))) +
        restrict (by omega : a ≤ a + 2) (F t)) (Ici (0 : ℝ)) t := by
  exact (hasDerivAt_extendedDuhamel hν hF t).hasDerivWithinAt.congr_of_mem
    (fun r hr => (extendedDuhamel_eq ν F hr).symm) ht

end VelocityDetection.PeriodicSpace.Jets
end

noncomputable section
namespace VelocityDetection.PeriodicSpace.Jets
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open scoped Topology ContDiff ZeroAtInfty BigOperators

@[simp] theorem restrict_laplace {n a b : ℕ} (hab : a ≤ b)
    (J : compatibleJets n (b+2)) :
    restrict hab (laplaceJet J) = laplaceJet (restrict (Nat.add_le_add_right hab 2) J) := by
  change restrictL hab (∑ i : Fin n, differentiate i (differentiate i J)) = _
  rw [map_sum]
  simp only [restrictL_apply, restrict_differentiate, laplaceJet]

theorem laplace_integral_heat {a : ℕ} {F : ℝ → compatibleJets 2 (a+2)}
    (hF : Continuous F) (ν t : ℝ) :
    laplaceJet (∫ r in (0:ℝ)..t, heat ν (t-r) (F r)) =
      ∫ r in (0:ℝ)..t, heat ν (t-r) (laplaceJet (F r)) := by
  have hc : Continuous (fun r : ℝ => (t-r,F r)) :=
    (continuous_const.sub continuous_id).prodMk hF
  have hh := (continuous_heat_joint (a := a+2) ν).comp hc
  have he := (laplaceL 2 a).intervalIntegral_comp_comm (μ := volume) (hh.intervalIntegrable 0 t)
  simpa only [comp_def, laplaceL_apply, laplace_heat] using he.symm

end VelocityDetection.PeriodicSpace.Jets
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_Periodization
attribute [-simp] _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_restrict
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.Periodization
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators
open PeriodicSpace
variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem extend_eq_chart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → Coord n → E}
    (hs : ∀ t X, f t X ≠ 0 → ∀ i, X i ∈ Ioo (0:ℝ) 1)
    (t : ℝ) {X : Coord n} (hX : ∀ i, X i ∈ Icc (0:ℝ) 1) :
    extend f t X = f t X := by
  classical
  rw [extend, tsum_eq_single (0 : Fin n → ℤ)]
  · simp
  · intro k hk
    by_contra hn
    have hh := hs t (X-lattice k) hn
    have hz : k = 0 := by
      ext i
      have hi := hh i
      have hXi := hX i
      change 0 < X i - (k i:ℝ) ∧ X i - (k i:ℝ) < 1 at hi
      have hklo : (-1:ℝ) < (k i:ℝ) := by linarith [hXi.1,hi.2]
      have hkhi : (k i:ℝ) < 1 := by linarith [hXi.2,hi.1]
      have h₁ : (-1:ℤ) < k i := by exact_mod_cast hklo
      have h₂ : k i < (1:ℤ) := by exact_mod_cast hkhi
      change k i = 0
      omega
    exact hk hz

end VelocityDetection.Periodization
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_ChartRouting
attribute [-simp] _root_.OAI.VelocityDetection.Effective.ChartRecipe.cast_radius _root_.OAI.VelocityDetection.Effective.ChartRecipe.cast_scale _root_.OAI.VelocityDetection.Effective.ChartRecipe.cast_targetHeight _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_path _root_.OAI.VelocityDetection.Effective.Recipe.eval_center _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.ChartRouting
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators
open Expanding CenterPaths SpatialCalculus
variable (A : RoutingData)

theorem path_source (N n : ℕ) (c : A.Instruction n) {s : ℝ} (hs : s ≤ n) :
    path A N n c s = origin + ![scale A N * A.source n c,-scale A N] := by
  unfold path
  rw [center_source_collar]
  norm_num only [div_one]
  linarith

theorem velocity_source (N n : ℕ) (c : A.Instruction n) {s : ℝ} (hs : s ≤ n) :
    deriv (path A N n c) s = 0 := by
  unfold path
  rw [deriv_const_add]
  · exact velocity_source_collar _ _ (by norm_num only [div_one] <;> linarith)

theorem velocity_target (N n : ℕ) (c : A.Instruction n) {s : ℝ} (hs : n+1 ≤ s) :
    deriv (path A N n c) s = 0 := by
  unfold path
  rw [deriv_const_add]
  · exact velocity_target_collar _ _ (by norm_num only [div_one] <;> linarith)

theorem nonterminal_bounds (N n : ℕ) (c : A.Instruction n) (hn : n < N)
    (hc : A.sign n c = -1) (s : ℝ) :
    (1/2-1/1024:ℝ) ≤ path A N n c s 1 := by
  have hk := scaled_address A N (A.source n c)
    ((A.source_count n c).trans (count_mono A.K_nonneg A.D_ge_one (by omega)))
  have hl := scaled_address A N (A.target n c)
    ((A.target_count n c).trans (count_mono A.K_nonneg A.D_ge_one (by omega)))
  have hS := scale_pos A N
  have hsmall := scale_small A N
  have he : targetHeight A N n c = -scale A N := by norm_num [targetHeight,hc]
  have hh := center_in_rectangle hS.le
    (show scale A N * (A.source n c:ℝ) ≤ (1/1024:ℝ) by nlinarith)
    (show scale A N * (A.target n c:ℝ) ≤ (1/1024:ℝ) by nlinarith)
    (show privateRow (scale A N) (A.source n c) ∈ Icc (-(1/1024):ℝ) 0 by
      dsimp [privateRow]; constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) (A.source n c)])
    (show -scale A N ∈ Icc (-(1/1024):ℝ) 0 by constructor <;> linarith)
    (show targetHeight A N n c / scale A N * scale A N ∈ Icc (-(1/1024):ℝ) 0 by
      rw [div_mul_cancel₀ _ (ne_of_gt hS),he]; constructor <;> linarith) (n:ℝ) 1 s
  change _ ≤ 1/2+center _ _ _ _ _ _ _ s 1
  linarith [hh.2.1]

theorem stage_zero_before (N n : ℕ) {s : ℝ} (hs : s ≤ n) (X : Coord 2) :
    stage A N n s X = 0 := by
  unfold stage
  apply Finset.sum_eq_zero
  intro c _
  rw [velocity_source A N n c hs,TranslationGates.field_zero_velocity]

theorem stage_zero_after (N n : ℕ) {s : ℝ} (hs : n+1 ≤ s) (X : Coord 2) :
    stage A N n s X = 0 := by
  unfold stage
  apply Finset.sum_eq_zero
  intro c _
  rw [velocity_target A N n c hs,TranslationGates.field_zero_velocity]

theorem stage_divergence (N n : ℕ) (s : ℝ) (X : Coord 2) :
    divergence (stage A N n) s X = 0 := by
  unfold stage
  rw [divergence_sum]
  · apply Finset.sum_eq_zero
    intro c _
    exact TranslationGates.divergence_field (radius A N) (path A N n c s)
      (deriv (path A N n c) s) X
  · intro c _ s
    exact TranslationGates.contDiff_field (radius A N) (path A N n c s)
      (deriv (path A N n c) s)

theorem paths_separated (N n : ℕ) (c d : A.Instruction n) (hcd : c ≠ d) (s : ℝ) :
    ∃ i : Fin 2, 16*radius A N ≤ |path A N n c s i - path A N n d s i| := by
  obtain ⟨i,hi⟩ := CenterPaths.separated (scale_pos A N).le le_rfl (n:ℝ) 1
    (targetHeight A N n c / scale A N) (targetHeight A N n d / scale A N) s
    ((A.source_injective n).ne hcd) ((A.target_injective n).ne hcd)
  refine ⟨i,?_⟩
  simpa only [path,Pi.add_apply,add_sub_add_left_eq_sub,radius,mul_div_cancel₀ _ (by norm_num : (16:ℝ) ≠ 0)] using hi

theorem stage_plateau (N n : ℕ) (c : A.Instruction n) (s : ℝ) (X : Coord 2)
    (hX : ∀ i, |X i - path A N n c s i| ≤ radius A N) :
    stage A N n s X = deriv (path A N n c) s := by
  exact TranslationGates.array_plateau (radius_pos A N)
    (fun c => path A N n c s) (fun c => deriv (path A N n c) s)
    (fun c _ d _ h => paths_separated A N n c d h s) (Finset.mem_univ c) X hX

end VelocityDetection.ChartRouting
end

noncomputable section
namespace VelocityDetection.ChartRouting
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators
open Expanding CenterPaths SpatialCalculus Periodization
variable (A : RoutingData)

theorem compact_chartSet : IsCompact chartSet := isCompact_Icc

theorem prefix_divergence (N : ℕ) (s : ℝ) (X : Coord 2) :
    divergence (finiteField A N) s X = 0 := by
  unfold finiteField
  rw [divergence_sum]
  · apply Finset.sum_eq_zero
    intro n _
    exact stage_divergence A N n s X
  · intro n _ t
    exact contDiff_slice (contDiff_stage A N n) t

theorem prefix_zero_after (N : ℕ) {s : ℝ} (hs : N ≤ s) (X : Coord 2) :
    finiteField A N s X = 0 := by
  unfold finiteField
  apply Finset.sum_eq_zero
  intro n hn
  apply stage_zero_after A N n _ X
  have h : (n:ℝ)+1 ≤ N := by exact_mod_cast Finset.mem_range.mp hn
  exact h.trans hs

theorem prefix_eq_stage (N n : ℕ) (hn : n < N) {s : ℝ} (hs : s ∈ Icc (n:ℝ) (n+1))
    (X : Coord 2) : finiteField A N s X = stage A N n s X := by
  unfold finiteField
  apply Finset.sum_eq_single n
  · intro k _ hkn
    rcases lt_or_gt_of_ne hkn with h | h
    · apply stage_zero_after A N k _ X
      have hh : (k:ℝ)+1 ≤ n := by exact_mod_cast h
      exact hh.trans hs.1
    · apply stage_zero_before A N k _ X
      have hh : (n:ℝ)+1 ≤ k := by exact_mod_cast h
      exact hs.2.trans hh
  · exact fun h => (h (Finset.mem_range.mpr hn)).elim

theorem periodicPrefix_chart (N : ℕ) (s : ℝ) {X : Coord 2}
    (hX : ∀ i, X i ∈ Icc (0:ℝ) 1) : periodicPrefix A N s X = finiteField A N s X := by
  apply extend_eq_chart _ s hX
  intro t Y hY
  exact chartSet_interior (prefix_support A N t Y hY)

theorem periodicPrefix_plateau (N n : ℕ) (c : A.Instruction n) (hn : n < N)
    {s : ℝ} (hs : s ∈ Icc (n:ℝ) (n+1)) (X : Coord 2)
    (hX : ∀ i, |X i - path A N n c s i| ≤ radius A N) :
    periodicPrefix A N s X = deriv (path A N n c) s := by
  have hK := path_neighborhood A N n c hn s X
    (fun i => (hX i).trans (by linarith [radius_pos A N]))
  rw [periodicPrefix_chart A N s (fun i => ⟨(chartSet_interior hK i).1.le,
    (chartSet_interior hK i).2.le⟩),prefix_eq_stage A N n hn hs X]
  exact stage_plateau A N n c s X hX

end VelocityDetection.ChartRouting
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_Cutoff
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.Cutoff
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Filter
open scoped Topology ContDiff

theorem hasDerivAt_joinAt {f g fd gd : ℝ → ℝ} {c : ℝ}
    (hf : ∀ x, HasDerivAt f (fd x) x) (hg : ∀ x, HasDerivAt g (gd x) x)
    (hval : f c = g c) (hder : fd c = gd c) (x : ℝ) :
    HasDerivAt (joinAt c f g) (joinAt c fd gd x) x := by
  rcases lt_trichotomy x c with hxc | hxc | hcx
  · have he : joinAt c f g =ᶠ[𝓝 x] f := by
      filter_upwards [eventually_lt_nhds hxc] with y hy
      simp [joinAt, hy.le]
    simpa [joinAt, hxc.le] using (hf x).congr_of_eventuallyEq he
  · subst x
    have hl : HasDerivWithinAt (joinAt c f g) (fd c) (Iic c) c := by
      apply (hf c).hasDerivWithinAt.congr
      · intro y hy
        simp [joinAt, mem_Iic.mp hy]
      · simp [joinAt]
    have hr : HasDerivWithinAt (joinAt c f g) (fd c) (Ici c) c := by
      rw [hder]
      apply (hg c).hasDerivWithinAt.congr
      · intro y hy
        dsimp [joinAt]
        split_ifs with hyc
        · have : y = c := le_antisymm hyc hy
          subst y
          exact hval
        · rfl
      · simp [joinAt, hval]
    simpa [joinAt, Iic_union_Ici] using hl.union hr
  · have he : joinAt c f g =ᶠ[𝓝 x] g := by
      filter_upwards [eventually_gt_nhds hcx] with y hy
      simp [joinAt, not_le.mpr hy]
    simpa [joinAt, not_le.mpr hcx] using (hg x).congr_of_eventuallyEq he

theorem continuous_joinAt {f g : ℝ → ℝ} {c : ℝ} (hf : Continuous f)
    (hg : Continuous g) (hval : f c = g c) : Continuous (joinAt c f g) := by
  apply Continuous.if_le hf hg continuous_id continuous_const
  intro x hx
  change x = c at hx
  simpa only [hx] using hval

theorem hasDerivAt_polynomial (s : ℝ) : HasDerivAt polynomial (polynomialD s) s := by
  convert! (((hasDerivAt_id s).pow 3).const_mul 10 |>.sub
    (((hasDerivAt_id s).pow 4).const_mul 15)).add
    (((hasDerivAt_id s).pow 5).const_mul 6) using 1
  all_goals try with_reducible_and_instances rfl
  simp only [polynomialD, id_eq]
  ring

theorem hasDerivAt_polynomialD (s : ℝ) : HasDerivAt polynomialD (polynomialDD s) s := by
  convert! (((hasDerivAt_id s).pow 2).const_mul 30 |>.sub
    (((hasDerivAt_id s).pow 3).const_mul 60)).add
    (((hasDerivAt_id s).pow 4).const_mul 30) using 1
  all_goals try with_reducible_and_instances rfl
  simp only [polynomialDD, id_eq]
  ring

theorem hasDerivAt_step (s : ℝ) : HasDerivAt step (stepD s) s := by
  apply hasDerivAt_joinAt (fun x => hasDerivAt_const x 0)
    (hasDerivAt_joinAt hasDerivAt_polynomial (fun x => hasDerivAt_const x 1) ?_ ?_)
    <;> norm_num [joinAt, polynomial, polynomialD]

theorem hasDerivAt_stepD (s : ℝ) : HasDerivAt stepD (stepDD s) s := by
  apply hasDerivAt_joinAt (fun x => hasDerivAt_const x 0)
    (hasDerivAt_joinAt hasDerivAt_polynomialD (fun x => hasDerivAt_const x 0) ?_ ?_)
    <;> norm_num [joinAt, polynomialD, polynomialDD]

@[simp] theorem deriv_step : deriv step = stepD := funext (fun s => (hasDerivAt_step s).deriv)

@[simp] theorem deriv_stepD : deriv stepD = stepDD := funext (fun s => (hasDerivAt_stepD s).deriv)

theorem continuous_stepDD : Continuous stepDD := by
  apply continuous_joinAt continuous_const
    (continuous_joinAt (by unfold polynomialDD; fun_prop) continuous_const ?_)
    <;> norm_num [polynomialDD, joinAt]

theorem contDiff_step : ContDiff ℝ 2 step := by
  have hdiff : Differentiable ℝ step := fun x => (hasDerivAt_step x).differentiableAt
  have hdiffD : Differentiable ℝ stepD := fun x => (hasDerivAt_stepD x).differentiableAt
  have hD : ContDiff ℝ 1 stepD := by
    rw [contDiff_one_iff_deriv, deriv_stepD]
    exact ⟨hdiffD, continuous_stepDD⟩
  rw [show (2 : ℕ∞ω) = 1 + 1 by norm_num, contDiff_succ_iff_deriv, deriv_step]
  exact ⟨hdiff, by simp, hD⟩

theorem step_of_nonpos {s : ℝ} (hs : s ≤ 0) : step s = 0 := by
  simp [step, joinAt, hs]

theorem step_of_one_le {s : ℝ} (hs : 1 ≤ s) : step s = 1 := by
  have hn : ¬s ≤ 0 := by linarith
  dsimp [step, joinAt]
  rw [ite_eq_right hn]
  split_ifs with hs1
  · have : s = 1 := le_antisymm hs1 hs
    norm_num [this, polynomial]
  · rfl

theorem stepD_nonneg (s : ℝ) : 0 ≤ stepD s := by
  unfold stepD joinAt
  split_ifs
  · exact le_rfl
  · have heq : polynomialD s = 30 * s ^ 2 * (1 - s) ^ 2 := by
      unfold polynomialD
      ring
    rw [heq]
    positivity
  · exact le_rfl

theorem monotone_step : Monotone step := by
  apply monotone_of_deriv_nonneg (fun x => (hasDerivAt_step x).differentiableAt)
  simpa only [deriv_step] using stepD_nonneg

theorem step_mem_Icc (s : ℝ) : 0 ≤ step s ∧ step s ≤ 1 := by
  constructor
  · rcases le_total s 0 with hs | hs
    · rw [step_of_nonpos hs]
    · simpa only [step_of_nonpos (le_refl 0)] using monotone_step hs
  · rcases le_total 1 s with hs | hs
    · rw [step_of_one_le hs]
    · simpa only [step_of_one_le (le_refl 1)] using monotone_step hs

end VelocityDetection.Cutoff
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_SmoothBump
attribute [-instance] _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets _root_.OAI.VelocityDetection.TailSpace.instCompleteSpaceSubtypeProdZeroAtInftyContinuousMapCoordRealAEEqFunVolumeMemAddSubgroupLpOfNatENNRealSubmoduleCompatible
attribute [-simp] _root_.OAI.VelocityDetection.Cylinder.join_split _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_clock _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_duration _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_localTime _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_weight _root_.OAI.VelocityDetection.Effective.Recipe.eval_packet _root_.OAI.VelocityDetection.Effective.Recipe.eval_step _root_.OAI.VelocityDetection.HeatKernels.integral_kernel _root_.OAI.VelocityDetection.HeatKernels.integral_normal _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.entry_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.TailSpace.Jets.glue_value _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_add _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.heat_zero _root_.OAI.VelocityDetection.TailSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.TailSpace.Jets.norm_translate _root_.OAI.VelocityDetection.TailSpace.Jets.productL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrictL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_entry _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_product _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_restrict _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_add _root_.OAI.VelocityDetection.TailSpace.Jets.translate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.translate_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_zero _root_.OAI.VelocityDetection.TailSpace.Jets.value_add _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSupportedCurve _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.TailSpace.Jets.value_product _root_.OAI.VelocityDetection.TailSpace.Jets.value_smul _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.TailSpace.eval_apply _root_.OAI.VelocityDetection.TailSpace.mul_apply _root_.OAI.VelocityDetection.TailSpace.norm_translate _root_.OAI.VelocityDetection.TailSpace.ofCompact_apply _root_.OAI.VelocityDetection.TailSpace.toC0_apply _root_.OAI.VelocityDetection.TailSpace.toL1_apply _root_.OAI.VelocityDetection.TailSpace.translate_add _root_.OAI.VelocityDetection.TailSpace.translate_apply _root_.OAI.VelocityDetection.TailSpace.translate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.SmoothBump
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators
open TranslationGates SpatialCalculus

theorem profile_bounds (s : ℝ) : profile s ∈ Icc (0:ℝ) 1 := by
  have h₁ := Real.smoothTransition.nonneg (3*s+3)
  have h₂ := Real.smoothTransition.nonneg (3-3*s)
  have h₃ := Real.smoothTransition.le_one (3*s+3)
  have h₄ := Real.smoothTransition.le_one (3-3*s)
  exact ⟨mul_nonneg h₁ h₂,(mul_le_mul h₃ h₄ h₂ (by norm_num)).trans_eq (by ring)⟩

@[simp] theorem profile_center : profile 0 = 1 := by
  apply window_one
  norm_num

theorem second_bound (s : ℝ) : |deriv (deriv profile) s| ≤ bound :=
  exists_second_bound.choose_spec.2 s

@[simp] theorem packet_center (R : ℝ) : packet R 0 = 1 := by simp [packet]

theorem spatialD_zero (R : ℝ) : spatialD 0 (fun _ X => packet R X) =
    fun _ X => (deriv profile (X 0/R)/R)*profile (X 1/R) := by
  funext t X
  change deriv (fun s => profile (s/R)*profile (X 1/R)) (X 0) = _
  have h := (((contDiff_profile.differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) (X 0/R)).hasDerivAt).comp (X 0)
    ((hasDerivAt_id (X 0)).div_const R)).mul_const (profile (X 1/R))
  simpa only [Function.comp_def,id_eq,div_eq_mul_inv,one_mul] using h.deriv

theorem spatialD_one (R : ℝ) : spatialD 1 (fun _ X => packet R X) =
    fun _ X => profile (X 0/R)*(deriv profile (X 1/R)/R) := by
  funext t X
  change deriv (fun s => profile (X 0/R)*profile (s/R)) (X 1) = _
  have h := (((contDiff_profile.differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) (X 1/R)).hasDerivAt).comp (X 1)
    ((hasDerivAt_id (X 1)).div_const R)).const_mul (profile (X 0/R))
  simpa only [Function.comp_def,id_eq,div_eq_mul_inv,one_mul] using h.deriv

theorem spatialD_zero_zero (R : ℝ) : spatialD 0 (spatialD 0 (fun _ X => packet R X)) =
    fun _ X => (deriv (deriv profile) (X 0/R)/R^2)*profile (X 1/R) := by
  rw [spatialD_zero]
  funext t X
  have hdiff : Differentiable ℝ (deriv profile) :=
    (contDiff_infty_iff_deriv.mp contDiff_profile).2.differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  change deriv (fun s => (deriv profile (s/R)/R)*profile (X 1/R)) (X 0) = _
  have h := ((((hdiff (X 0/R)).hasDerivAt).comp (X 0)
    ((hasDerivAt_id (X 0)).div_const R)).div_const R).mul_const (profile (X 1/R))
  convert! h.deriv using 1
  all_goals try with_reducible_and_instances rfl
  simp only [div_eq_mul_inv]
  ring

theorem spatialD_one_one (R : ℝ) : spatialD 1 (spatialD 1 (fun _ X => packet R X)) =
    fun _ X => profile (X 0/R)*(deriv (deriv profile) (X 1/R)/R^2) := by
  rw [spatialD_one]
  funext t X
  have hdiff : Differentiable ℝ (deriv profile) :=
    (contDiff_infty_iff_deriv.mp contDiff_profile).2.differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  change deriv (fun s => profile (X 0/R)*(deriv profile (s/R)/R)) (X 1) = _
  have h := ((((hdiff (X 1/R)).hasDerivAt).comp (X 1)
    ((hasDerivAt_id (X 1)).div_const R)).div_const R).const_mul (profile (X 0/R))
  convert! h.deriv using 1
  all_goals try with_reducible_and_instances rfl
  simp only [div_eq_mul_inv]
  ring

theorem laplacian_packet (R t : ℝ) (X : Coord 2) :
    laplacian (fun _ X => packet R X) t X =
      (deriv (deriv profile) (X 0/R)*profile (X 1/R)+
        profile (X 0/R)*deriv (deriv profile) (X 1/R))/R^2 := by
  simp only [laplacian,Fin.sum_univ_two,spatialD_zero_zero,spatialD_one_one]
  ring

theorem laplacian_bound {R : ℝ} (hR : 0 < R) (t : ℝ) (X : Coord 2) :
    |laplacian (fun _ X => packet R X) t X| ≤ 2*(bound:ℝ)/R^2 := by
  rw [laplacian_packet,abs_div,abs_of_pos (sq_pos_of_pos hR)]
  apply div_le_div_of_nonneg_right _ (sq_nonneg R)
  have hp (s : ℝ) : |profile s| ≤ 1 := by rw [abs_of_nonneg (profile_bounds s).1]; exact (profile_bounds s).2
  have h₁ := mul_le_mul (second_bound (X 0/R)) (hp (X 1/R)) (abs_nonneg _) (Nat.cast_nonneg bound)
  have h₂ := mul_le_mul (hp (X 0/R)) (second_bound (X 1/R)) (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
  have h := abs_add_le (deriv (deriv profile) (X 0/R)*profile (X 1/R))
    (profile (X 0/R)*deriv (deriv profile) (X 1/R))
  simp only [abs_mul] at h
  nlinarith

theorem eventually_packet_zero {R : ℝ} (hR : 0 < R) {X : Coord 2}
    (hX : ∃ i, R < |X i|) : packet R =ᶠ[𝓝 X] 0 := by
  obtain ⟨i,hi⟩ := hX
  have h : ∀ᶠ Y : Coord 2 in 𝓝 X, R < |Y i| :=
    (isOpen_lt continuous_const ((continuous_apply i).abs)).mem_nhds hi
  exact h.mono (fun X hX => packet_zero hR ⟨i,hX.le⟩)

theorem transport {R t : ℝ} (hR : 0 < R) {c : ℝ → Coord 2}
    (hc : Differentiable ℝ c) (a : VectorField 2)
    (hp : ∀ X, (∀ i, |X i-c t i| ≤ R) → a t X = deriv c t) (X : Coord 2) :
    deriv (fun r => packet R (X-c r)) t +
      advection a (fun r Y => packet R (Y-c r)) t X = 0 := by
  have hdiff := (contDiff_packet R).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  have ht := (hdiff (X-c t)).hasFDerivAt.comp_hasDerivAt t ((hc t).hasDerivAt.const_sub X)
  have ha : advection a (fun r Y => packet R (Y-c r)) t X =
      fderiv ℝ (packet R) (X-c t) (a t X) := by
    rw [fderiv_apply_eq_sum hdiff]
    apply Finset.sum_congr rfl
    intro i _
    rw [congrFun (congrFun (spatialD_translate i (fun _ Y => packet R Y) c) t) X]
    rfl
  simp only [Function.comp_def] at ht
  rw [ht.deriv,ha]
  by_cases hX : ∀ i, |X i-c t i| ≤ R
  · rw [hp X hX,map_neg]
    ring
  · obtain ⟨i,hi⟩ := not_forall.mp hX
    have he := eventually_packet_zero hR (X := X-c t) ⟨i,lt_of_not_ge hi⟩
    rw [he.fderiv_eq]
    simp

end VelocityDetection.SmoothBump
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_BurstSchedule
attribute [-simp] _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_duration _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_localTime _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.BurstSchedule
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators
open SmoothProfiles

theorem amplitude_bounds (r : ℝ) : amplitude r ∈ Icc (0:ℝ) 1 := by
  have hh := Real.smoothTransition.monotone (show 8*r-7 ≤ 8*r by linarith)
  exact ⟨sub_nonneg.mpr hh,by
    unfold amplitude
    linarith [Real.smoothTransition.nonneg (8*r-7),Real.smoothTransition.le_one (8*r)]⟩

theorem phase_bounds (N : ℕ) (r : ℝ) : phase N r ∈ Icc (0:ℝ) N := by
  have hh := Real.smoothTransition.monotone (show 8*r-5 ≤ 8*r-1 by linarith)
  have hz : 0 ≤ step (8*r-1)-step (8*r-5) := sub_nonneg.mpr hh
  have h1 : step (8*r-1)-step (8*r-5) ≤ 1 := by
    linarith [Real.smoothTransition.nonneg (8*r-5),Real.smoothTransition.le_one (8*r-1)]
  exact ⟨mul_nonneg (Nat.cast_nonneg _) hz,(mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg N)).trans_eq (mul_one _)⟩

theorem amplitude_before {r : ℝ} (hr : r ≤ 0) : amplitude r = 0 := by
  rw [amplitude, step,Real.smoothTransition.zero_of_nonpos (by linarith : 8*r ≤ 0),
    Real.smoothTransition.zero_of_nonpos (by linarith : 8*r-7 ≤ 0),sub_self]

theorem amplitude_after {r : ℝ} (hr : 1 ≤ r) : amplitude r = 0 := by
  rw [amplitude, step,Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 8*r),
    Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 8*r-7),sub_self]

theorem amplitude_middle {r : ℝ} (hr : r ∈ Icc (1/8:ℝ) (7/8)) : amplitude r = 1 := by
  rw [amplitude, step,Real.smoothTransition.one_of_one_le (by linarith [hr.1] : 1 ≤ 8*r),
    Real.smoothTransition.zero_of_nonpos (by linarith [hr.2] : 8*r-7 ≤ 0),sub_zero]

theorem phase_before (N : ℕ) {r : ℝ} (hr : r ≤ 1/8) : phase N r = 0 := by
  rw [phase, step,Real.smoothTransition.zero_of_nonpos (by linarith : 8*r-1 ≤ 0),
    Real.smoothTransition.zero_of_nonpos (by linarith : 8*r-5 ≤ 0),sub_self,mul_zero]

theorem phase_after (N : ℕ) {r : ℝ} (hr : 3/4 ≤ r) : phase N r = 0 := by
  rw [phase, step,Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 8*r-1),
    Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 8*r-5),sub_self,mul_zero]

theorem phase_middle (N : ℕ) {r : ℝ} (hr : r ∈ Icc (1/4:ℝ) (5/8)) : phase N r = N := by
  rw [phase, step,Real.smoothTransition.one_of_one_le (by linarith [hr.1] : 1 ≤ 8*r-1),
    Real.smoothTransition.zero_of_nonpos (by linarith [hr.2] : 8*r-5 ≤ 0),sub_zero,mul_one]

theorem deriv_amplitude_middle {r : ℝ} (hr : r ∈ Icc (1/8:ℝ) (7/8)) :
    deriv amplitude r = 0 := by
  rw [deriv_amplitude,pulse_zero_of_one_le (by linarith [hr.1] : 1 ≤ 8*r),
    pulse_zero_of_nonpos (by linarith [hr.2] : 8*r-7 ≤ 0),sub_self,mul_zero]

theorem source_at_zero (N : ℕ) (r : ℝ) : deriv amplitude r = 0 ∨ phase N r = 0 := by
  by_cases h₁ : r < 1/8
  · exact Or.inr (phase_before N h₁.le)
  by_cases h₂ : 7/8 < r
  · exact Or.inr (phase_after N (by linarith))
  exact Or.inl (deriv_amplitude_middle ⟨le_of_not_gt h₁,le_of_not_gt h₂⟩)

theorem barrier_slope {s : ℝ} (hs : s ∈ Icc (1/3:ℝ) (2/3)) : 1 ≤ Cutoff.stepD s := by
  have h₀ : ¬ s ≤ 0 := by linarith [hs.1]
  have h₁ : s ≤ 1 := by linarith [hs.2]
  simp only [Cutoff.stepD,Cutoff.joinAt,ite_eq_right h₀,ite_eq_left h₁,Cutoff.polynomialD]
  have hq : 2/9 ≤ s*(1-s) := by nlinarith [mul_nonneg (sub_nonneg.mpr hs.1) (sub_nonneg.mpr hs.2)]
  have hsq : (2/9:ℝ)^2 ≤ (s*(1-s))^2 := pow_le_pow_left₀ (by norm_num) hq 2
  nlinarith

theorem error_sum (L : ℕ) : ∑ k ∈ Finset.range L, error k = (1/8)*(1-(1/2)^L) := by
  induction L with
  | zero => simp
  | succ L ih => rw [Finset.sum_range_succ,ih,error,pow_succ]; ring

theorem error_sum_le (L : ℕ) : ∑ k ∈ Finset.range L, error k ≤ (1/8:ℝ) := by
  rw [error_sum]
  have hh : (0:ℝ) ≤ (1/2)^L := by positivity
  linarith

end VelocityDetection.BurstSchedule
end

noncomputable section
namespace VelocityDetection.BurstSchedule
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators
open SmoothProfiles
variable (A : RoutingData) (ν : ℝ)

theorem duration_error (hν : 0 ≤ ν) (k : ℕ) : ν*lapBound A k ≤ error k/(3*duration A ν k) := by
  have he : error k/(3*duration A ν k) = 1+ν*lapBound A k := by
    unfold duration
    field_simp [ne_of_gt (error_pos k),ne_of_gt (show 0 < 1+ν*lapBound A k by
      nlinarith [lapBound_pos A k])]
  rw [he]
  linarith

theorem weight_source (k : ℕ) (t : ℝ) : deriv (weight A ν k) t = 0 ∨ clock A ν k t = 0 := by
  rcases source_at_zero (k+1) (localTime A ν k t) with h | h
  · exact Or.inl (by rw [deriv_weight,h,zero_div])
  · exact Or.inr h

theorem contDiff_barrier (k : ℕ) : ContDiff ℝ 2 (barrier A ν k) := by
  exact contDiff_const.mul (Cutoff.contDiff_step.comp
    (((contDiff_localTime A ν k).of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))).add contDiff_const |>.div_const 3))

theorem deriv_barrier (k : ℕ) (t : ℝ) : deriv (barrier A ν k) t =
    error k/(3*duration A ν k)*Cutoff.stepD ((localTime A ν k t+1)/3) := by
  have ht := ((((hasDerivAt_id t).sub_const ((k:ℝ)+1)).div_const (duration A ν k)).add_const 1).div_const 3
  have hh := ((Cutoff.hasDerivAt_step ((localTime A ν k t+1)/3)).comp t ht).const_mul (error k)
  convert! hh.deriv using 1
  all_goals try with_reducible_and_instances rfl
  ring

theorem barrier_bounds (k : ℕ) (t : ℝ) : barrier A ν k t ∈ Icc (0:ℝ) (error k) := by
  have hh := Cutoff.step_mem_Icc ((localTime A ν k t+1)/3)
  exact ⟨mul_nonneg (error_pos k).le hh.1,(mul_le_mul_of_nonneg_left hh.2 (error_pos k).le).trans_eq (mul_one _)⟩

theorem barrier_deriv_nonneg (hν : 0 ≤ ν) (k : ℕ) (t : ℝ) : 0 ≤ deriv (barrier A ν k) t := by
  rw [deriv_barrier]
  exact mul_nonneg (div_nonneg (error_pos k).le (mul_nonneg (by norm_num) (duration_pos A ν hν k).le))
    (Cutoff.stepD_nonneg _)

theorem barrier_deriv_large (hν : 0 ≤ ν) (k : ℕ) {t : ℝ}
    (ht : localTime A ν k t ∈ Icc (0:ℝ) 1) :
    ν*lapBound A k ≤ deriv (barrier A ν k) t := by
  rw [deriv_barrier]
  have h := barrier_slope (s := (localTime A ν k t+1)/3) ⟨by linarith [ht.1],by linarith [ht.2]⟩
  exact (duration_error A ν hν k).trans (le_mul_of_one_le_right (div_nonneg (error_pos k).le (mul_nonneg (by norm_num) (duration_pos A ν hν k).le)) h)

end VelocityDetection.BurstSchedule
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_PeriodizationExtendEventuallyEqFinite
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.Periodization
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators
open SpatialCalculus JointCalculus

theorem extend_eventuallyEq_finite {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → Coord n → E} {C : ℝ}
    (hs : ∀ t X, f t X ≠ 0 → ∀ i, |X i| ≤ C)
    (p : ℝ × Coord n) : ∃ N : ℕ,
    uncurry (extend f) =ᶠ[𝓝 p] (fun q => ∑ k ∈ box (n := n) N, f q.1 (q.2-lattice k)) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (‖p.2‖+C)
  refine ⟨N,?_⟩
  have hv : ∀ᶠ q : ℝ × Coord n in 𝓝 p, ‖q.2‖+C < N :=
    (isOpen_lt (continuous_snd.norm.add_const C) continuous_const).mem_nhds hN
  exact hv.mono (fun q hq => extend_finite hs hq q.1)

theorem divergence_congr_nhds {n : ℕ} {a b : VectorField n}
    (ha : ContDiff ℝ ∞ (uncurry a)) (hb : ContDiff ℝ ∞ (uncurry b))
    {t : ℝ} {X : Coord n} (he : uncurry a =ᶠ[𝓝 (t,X)] uncurry b) :
    divergence a t X = divergence b t X := by
  apply Finset.sum_congr rfl
  intro i _
  have hai : ContDiff ℝ ∞ (uncurry (fun t X => a t X i)) := (contDiff_apply ℝ ℝ i).comp ha
  have hbi : ContDiff ℝ ∞ (uncurry (fun t X => b t X i)) := (contDiff_apply ℝ ℝ i).comp hb
  rw [spatialD_eq hai,spatialD_eq hbi]
  exact ((eventuallyEq_dAlong (0,Pi.single i 1)
    (he.mono (fun q h => congrFun h i))).eq_of_nhds)

theorem divergence_extend {a : VectorField 2} {C : ℝ}
    (ha : ContDiff ℝ ∞ (uncurry a))
    (hs : ∀ t X, a t X ≠ 0 → ∀ i, |X i| ≤ C)
    (hdiv : ∀ t X, divergence a t X = 0) (t : ℝ) (X : Coord 2) :
    divergence (extend a) t X = 0 := by
  classical
  obtain ⟨N,hN⟩ := extend_eventuallyEq_finite hs (t,X)
  let v : (Fin 2 → ℤ) → VectorField 2 := fun k s Y => a s (Y-lattice k)
  have hv (k : Fin 2 → ℤ) : ContDiff ℝ ∞ (uncurry (v k)) :=
    ha.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const))
  have hvsum : ContDiff ℝ ∞ (uncurry (fun s Y => ∑ k ∈ box (n := 2) N, v k s Y)) :=
    ContDiff.sum (fun k _ => hv k)
  rw [divergence_congr_nhds (contDiff_extend ha hs) hvsum hN,
    divergence_sum (box (n := 2) N) v (fun k _ s => contDiff_slice (hv k) s)]
  apply Finset.sum_eq_zero
  intro k _
  change (∑ i : Fin 2, spatialD i (fun s Y => a s (Y-lattice k) i) t X) = 0
  have he (i : Fin 2) : spatialD i (fun s Y => a s (Y-lattice k) i) t X =
      spatialD i (fun s Y => a s Y i) t (X-lattice k) :=
    congrFun (congrFun (spatialD_translate i (fun s Y => a s Y i) (fun _ => lattice k)) t) X
  simp_rw [he]
  exact hdiv t (X-lattice k)

end VelocityDetection.Periodization
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_ChartRoutingPeriodicPrefixDivergence
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.ChartRouting
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators
variable (A : RoutingData)

theorem periodicPrefix_divergence (N : ℕ) (t : ℝ) (X : Coord 2) :
    divergence (periodicPrefix A N) t X = 0 := by
  apply Periodization.divergence_extend (C := 1) (contDiff_prefix A N) _
    (prefix_divergence A N)
  intro s Y hY i
  have hh := chartSet_interior (prefix_support A N s Y hY) i
  rw [abs_of_pos hh.1]
  exact hh.2.le

end VelocityDetection.ChartRouting
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_CenterPathsSignedCenter
attribute [-instance] _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets _root_.OAI.VelocityDetection.TailSpace.instCompleteSpaceSubtypeProdZeroAtInftyContinuousMapCoordRealAEEqFunVolumeMemAddSubgroupLpOfNatENNRealSubmoduleCompatible
attribute [-simp] _root_.OAI.VelocityDetection.Cylinder.join_split _root_.OAI.VelocityDetection.Effective.Recipe.eval_center _root_.OAI.VelocityDetection.Effective.Recipe.eval_theta _root_.OAI.VelocityDetection.HeatKernels.integral_kernel _root_.OAI.VelocityDetection.HeatKernels.integral_normal _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothBump.packet_center _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.entry_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.TailSpace.Jets.glue_value _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_add _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.heat_zero _root_.OAI.VelocityDetection.TailSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.TailSpace.Jets.norm_translate _root_.OAI.VelocityDetection.TailSpace.Jets.productL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrictL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_entry _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_product _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_restrict _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_add _root_.OAI.VelocityDetection.TailSpace.Jets.translate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.translate_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_zero _root_.OAI.VelocityDetection.TailSpace.Jets.value_add _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSupportedCurve _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.TailSpace.Jets.value_product _root_.OAI.VelocityDetection.TailSpace.Jets.value_smul _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.TailSpace.eval_apply _root_.OAI.VelocityDetection.TailSpace.mul_apply _root_.OAI.VelocityDetection.TailSpace.norm_translate _root_.OAI.VelocityDetection.TailSpace.ofCompact_apply _root_.OAI.VelocityDetection.TailSpace.toC0_apply _root_.OAI.VelocityDetection.TailSpace.toL1_apply _root_.OAI.VelocityDetection.TailSpace.translate_add _root_.OAI.VelocityDetection.TailSpace.translate_apply _root_.OAI.VelocityDetection.TailSpace.translate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.CenterPaths
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators

theorem signed_source_negative (a T S S' σ₁ : ℝ) (k l : ℕ) :
    signedCenter a T S S' (-1) σ₁ k l = center a T S S' σ₁ k l := by
  ext t i
  fin_cases i <;> simp [signedCenter]

end VelocityDetection.CenterPaths
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_JointCalculusTimeDEqDeriv
attribute [-instance] _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets _root_.OAI.VelocityDetection.TailSpace.instCompleteSpaceSubtypeProdZeroAtInftyContinuousMapCoordRealAEEqFunVolumeMemAddSubgroupLpOfNatENNRealSubmoduleCompatible
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.JointCalculus
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty

theorem timeD_eq_deriv {f : ScalarField 2} {t : ℝ} (ht : 0 ≤ t) (X : Coord 2)
    (hf : DifferentiableAt ℝ (uncurry f) (t, X)) :
    timeD f t X = deriv (fun s => f s X) t := by
  exact (hf.comp t (differentiableAt_id.prodMk (differentiableAt_const X))).derivWithin
    (uniqueDiffOn_Ici 0 t ht)

end VelocityDetection.JointCalculus
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_WeakVolterraIntegrableCausal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.WeakVolterra
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {T : ℝ} (hT : 0 ≤ T) (K : ℝ → ℝ → E →L[ℝ] E) (β : ℝ → ℝ)
variable (hK : ContinuousOn (fun p : ℝ × ℝ × E => K p.1 p.2.1 p.2.2) (Ioi (0 : ℝ) ×ˢ univ))
variable (hβ : IntegrableOn β (Ioc (0 : ℝ) T))
variable (hβ0 : ∀ s ∈ Ioc (0 : ℝ) T, 0 ≤ β s)
variable (hbound : ∀ s ∈ Ioc (0 : ℝ) T, ∀ r : ℝ, ∀ v : E, ‖K s r v‖ ≤ β s * ‖v‖)

include hK hβ hβ0 hbound

theorem integrable_causal (q : Curve T E) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntegrableOn (fun s => K s (t - s) (extend hT q (t - s))) (Ioc (0 : ℝ) t) := by
  have hh := (integrableOn_indicator_iff measurableSet_Iic).mp
    (integrable_raw hT K β hK hβ hβ0 hbound q t)
  simpa only [Iic_inter_Ioc_of_le ht.2] using hh

end VelocityDetection.WeakVolterra
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_ParabolicComparison
attribute [-instance] _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets _root_.OAI.VelocityDetection.TailSpace.instCompleteSpaceSubtypeProdZeroAtInftyContinuousMapCoordRealAEEqFunVolumeMemAddSubgroupLpOfNatENNRealSubmoduleCompatible
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.ParabolicComparison
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators

theorem second_deriv_nonneg {f : ℝ → ℝ} {x : ℝ}
    (hmin : IsLocalMin f x) (hc : ContinuousAt f x) : 0 ≤ deriv (deriv f) x := by
  by_contra hn
  have hneg : deriv (deriv f) x < 0 := lt_of_not_ge hn
  have hmax := isLocalMax_of_deriv_deriv_neg hneg hmin.deriv_eq_zero hc
  have heq : f =ᶠ[𝓝 x] (fun _ => f x) := by
    filter_upwards [hmin, hmax] with y hy₁ hy₂
    exact le_antisymm hy₂ hy₁
  have hz : deriv (deriv f) x = 0 := by
    simpa only [deriv_const', deriv_const] using heq.deriv.deriv_eq
  linarith

theorem deriv_nonpos_at_past_min {f : ℝ → ℝ} {t f' : ℝ} (ht : 0 < t)
    (hf : HasDerivAt f f' t) (hmin : ∀ s ∈ Icc 0 t, f t ≤ f s) : f' ≤ 0 := by
  apply le_of_tendsto (hf.tendsto_slope.mono_left (nhdsLT_le_nhdsNE t))
  filter_upwards [nhdsWithin_le_nhds (eventually_gt_nhds ht), self_mem_nhdsWithin] with s hs hs'
  change s < t at hs'
  have ha := hmin s ⟨hs.le, hs'.le⟩
  rw [slope_def_field]
  exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha) (sub_nonpos.mpr hs'.le)

end VelocityDetection.ParabolicComparison
end

noncomputable section
namespace VelocityDetection.ParabolicComparison
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped ZeroAtInfty

theorem spatialD_twice_eq_deriv {n : ℕ} (ρ : ScalarField n) (i : Fin n)
    (t : ℝ) (X : Coord n) :
    spatialD i (spatialD i ρ) t X =
      deriv (deriv (fun s => ρ t (update X i s))) (X i) := by
  simp only [spatialD, update_idem, update_self]

theorem spatial_minimum {n : ℕ} {ρ : ScalarField n} {t : ℝ} {X : Coord n}
    (hρ : Continuous (ρ t)) (hmin : ∀ Y, ρ t X ≤ ρ t Y) :
    (∀ i, spatialD i ρ t X = 0) ∧ 0 ≤ laplacian ρ t X := by
  have hm (i : Fin n) : IsLocalMin (fun s => ρ t (update X i s)) (X i) := by
    apply Filter.Eventually.of_forall
    intro s
    simpa only [update_eq_self] using hmin (update X i s)
  refine ⟨fun i => (hm i).deriv_eq_zero, ?_⟩
  unfold laplacian
  apply Finset.sum_nonneg
  intro i _
  rw [spatialD_twice_eq_deriv]
  exact second_deriv_nonneg (hm i) (hρ.comp (by fun_prop : Continuous (fun s => update X i s))).continuousAt

end VelocityDetection.ParabolicComparison
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_ChartTrace
attribute [-simp] _root_.OAI.VelocityDetection.Effective.ChartRecipe.cast_radius _root_.OAI.VelocityDetection.Effective.ChartRecipe.cast_scale _root_.OAI.VelocityDetection.Effective.ChartRecipe.cast_targetHeight _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_path _root_.OAI.VelocityDetection.Effective.Recipe.eval_center _root_.OAI.VelocityDetection.Effective.Recipe.eval_theta _root_.OAI.VelocityDetection.MachineTorus.trace_initial _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.SmoothBump.packet_center
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.ChartTrace
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators
open ChartRouting CenterPaths
variable (A : RoutingData) (tr : RoutingArray.Trace A) (N : ℕ)

theorem segment_source_collar (n : ℕ) {s : ℝ} (hs : 3*(s-n) ≤ 1/4) :
    segment A tr N n s = vertex A tr N n := by
  have ht : theta (n:ℝ) 1 0 s = 0 := by
    apply ramp_zero
    norm_num only [div_one,Nat.cast_zero]
    linarith
  unfold segment signedCenter
  rw [center_source_collar _ _ (by norm_num only [div_one]; exact hs),ht]
  unfold vertex
  congr 1
  ext i
  fin_cases i
  · simp
  · change -scale A N + (1-0)*(height A tr N n / scale A N + 1)*scale A N = height A tr N n
    rw [sub_zero,one_mul,add_mul,div_mul_cancel₀ _ (ne_of_gt (scale_pos A N))]
    ring

theorem segment_target_collar (n : ℕ) {s : ℝ} (hs : 11/4 ≤ 3*(s-n)) :
    segment A tr N n s = vertex A tr N (n+1) := by
  have ht : theta (n:ℝ) 1 0 s = 1 := by
    apply ramp_one
    norm_num only [div_one,Nat.cast_zero]
    linarith
  unfold segment signedCenter
  rw [center_target_collar _ _ (by norm_num only [div_one]; exact hs),ht]
  simp only [sub_self,zero_mul,div_mul_cancel₀ _ (ne_of_gt (scale_pos A N))]
  ext i
  fin_cases i <;> simp [vertex]

theorem segment_before (n : ℕ) {s : ℝ} (hs : s ≤ n) :
    segment A tr N n s = vertex A tr N n :=
  segment_source_collar A tr N n (by linarith)

theorem segment_after (n : ℕ) {s : ℝ} (hs : n+1 ≤ s) :
    segment A tr N n s = vertex A tr N (n+1) :=
  segment_target_collar A tr N n (by linarith)

theorem velocity_before (n : ℕ) {s : ℝ} (hs : s ≤ n) :
    deriv (segment A tr N n) s = 0 := by
  have hv : ∀ᶠ r : ℝ in 𝓝 s, 3*(r-n) < 1/4 :=
    (isOpen_lt (by fun_prop : Continuous (fun r : ℝ => 3*(r-n))) continuous_const).mem_nhds
      (show 3*(s-(n:ℝ)) < (1/4:ℝ) by linarith)
  have he : segment A tr N n =ᶠ[𝓝 s] fun _ => vertex A tr N n :=
    hv.mono (fun r hr => segment_source_collar A tr N n hr.le)
  rw [he.deriv_eq,deriv_const]

theorem velocity_after (n : ℕ) {s : ℝ} (hs : n+1 ≤ s) :
    deriv (segment A tr N n) s = 0 := by
  have hv : ∀ᶠ r : ℝ in 𝓝 s, 11/4 < 3*(r-n) :=
    (isOpen_lt continuous_const (by fun_prop : Continuous (fun r : ℝ => 3*(r-n)))).mem_nhds
      (show (11/4:ℝ) < 3*(s-(n:ℝ)) by linarith)
  have he : segment A tr N n =ᶠ[𝓝 s] fun _ => vertex A tr N (n+1) :=
    hv.mono (fun r hr => segment_target_collar A tr N n hr.le)
  rw [he.deriv_eq,deriv_const]

theorem route_before {s : ℝ} (hs : s ≤ 0) : route A tr N s = vertex A tr N 0 := by
  unfold route
  have hz : ∀ k ∈ Finset.range N, segment A tr N k s - vertex A tr N k = 0 := by
    intro k _
    rw [segment_before A tr N k (hs.trans (Nat.cast_nonneg _)),sub_self]
  rw [Finset.sum_eq_zero hz,add_zero]

theorem route_after {s : ℝ} (hs : N ≤ s) : route A tr N s = vertex A tr N N := by
  unfold route
  have he : ∀ k ∈ Finset.range N, segment A tr N k s = vertex A tr N (k+1) := by
    intro k hk
    apply segment_after
    have hh : (k:ℝ)+1 ≤ N := by exact_mod_cast Finset.mem_range.mp hk
    exact hh.trans hs
  rw [Finset.sum_congr rfl (fun k hk => congrArg (fun v => v-vertex A tr N k) (he k hk)),
    Finset.sum_range_sub]
  abel

theorem route_eq_segment (n : ℕ) (hn : n < N) {s : ℝ} (hs : s ∈ Icc (n:ℝ) (n+1)) :
    route A tr N s = segment A tr N n s := by
  classical
  have he := Finset.sum_subset (Finset.range_mono (show n+1 ≤ N by omega))
    (f := fun k => segment A tr N k s-vertex A tr N k) (by
      intro k _ hk
      have hnk : n+1 ≤ k := by simpa using hk
      have hh : (n:ℝ)+1 ≤ k := by exact_mod_cast hnk
      rw [segment_before A tr N k (hs.2.trans hh),sub_self])
  unfold route
  rw [← he,Finset.sum_range_succ]
  have hprev : ∀ k ∈ Finset.range n, segment A tr N k s = vertex A tr N (k+1) := by
    intro k hk
    apply segment_after
    have hh : (k:ℝ)+1 ≤ n := by exact_mod_cast Finset.mem_range.mp hk
    exact hh.trans hs.1
  rw [Finset.sum_congr rfl (fun k hk => congrArg (fun v => v-vertex A tr N k) (hprev k hk)),
    Finset.sum_range_sub]
  abel

theorem deriv_route (s : ℝ) : deriv (route A tr N) s =
    ∑ k ∈ Finset.range N, deriv (segment A tr N k) s := by
  have hh := (HasDerivAt.sum (u := Finset.range N) (fun k _ =>
    (((contDiff_segment A tr N k).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) s).hasDerivAt.sub_const
      (vertex A tr N k)))).const_add (vertex A tr N 0)
  change deriv (fun r => vertex A tr N 0 +
    ∑ k ∈ Finset.range N, (segment A tr N k r - vertex A tr N k)) s = _
  simpa only [Finset.sum_apply] using hh.deriv

theorem route_velocity_before {s : ℝ} (hs : s ≤ 0) : deriv (route A tr N) s = 0 := by
  rw [deriv_route]
  exact Finset.sum_eq_zero (fun k _ => velocity_before A tr N k (hs.trans (Nat.cast_nonneg _)))

theorem route_velocity_after {s : ℝ} (hs : N ≤ s) : deriv (route A tr N) s = 0 := by
  rw [deriv_route]
  apply Finset.sum_eq_zero
  intro k hk
  apply velocity_after
  have hh : (k:ℝ)+1 ≤ N := by exact_mod_cast Finset.mem_range.mp hk
  exact hh.trans hs

theorem route_velocity (n : ℕ) (hn : n < N) {s : ℝ} (hs : s ∈ Icc (n:ℝ) (n+1)) :
    deriv (route A tr N) s = deriv (segment A tr N n) s := by
  rw [deriv_route]
  apply Finset.sum_eq_single n
  · intro k _ hkn
    rcases lt_or_gt_of_ne hkn with h | h
    · apply velocity_after
      have hh : (k:ℝ)+1 ≤ n := by exact_mod_cast h
      exact hh.trans hs.1
    · apply velocity_before
      have hh : (n:ℝ)+1 ≤ k := by exact_mod_cast h
      exact hs.2.trans hh
  · exact fun h => (h (Finset.mem_range.mpr hn)).elim

theorem segment_eq_installed (n : ℕ) (h : tr.stopped n = false) :
    segment A tr N n = path A N n (tr.instruction n h) := by
  have hh : height A tr N n / scale A N = -1 := by
    simp [height,h,ne_of_gt (scale_pos A N)]
  have ht : height A tr N (n+1) = targetHeight A N n (tr.instruction n h) := by
    simp only [height,targetHeight,tr.sign_eq]
    cases tr.stopped (n+1) <;> norm_num
  unfold segment path
  rw [hh,ht,signed_source_negative,tr.source_eq,tr.target_eq]

theorem route_plateau (h : ∀ n < N, tr.stopped n = false) {s : ℝ}
    (hs : s ∈ Icc (0:ℝ) N) (X : Coord 2)
    (hX : ∀ i, |X i-route A tr N s i| ≤ radius A N) :
    periodicPrefix A N s X = deriv (route A tr N) s := by
  by_cases hN : N = 0
  · subst N
    have hz : s = 0 := le_antisymm (by simpa using hs.2) hs.1
    subst s
    rw [route_velocity_before A tr 0 le_rfl]
    change Periodization.extend (finiteField A 0) 0 X = 0
    simp [Periodization.extend,finiteField]
  by_cases he : s = N
  · subst s
    rw [route_velocity_after A tr N le_rfl]
    have hz : finiteField A N (N:ℝ) = 0 := funext (prefix_zero_after A N le_rfl)
    change Periodization.extend (finiteField A N) N X = 0
    simp [Periodization.extend,hz]
  have hn : ⌊s⌋₊ < N := (Nat.floor_lt hs.1).mpr (lt_of_le_of_ne hs.2 he)
  have hsn : s ∈ Icc (⌊s⌋₊:ℝ) (⌊s⌋₊+1) := ⟨Nat.floor_le hs.1,(Nat.lt_floor_add_one s).le⟩
  rw [route_eq_segment A tr N _ hn hsn,segment_eq_installed A tr N _ (h _ hn)] at hX
  rw [route_velocity A tr N _ hn hsn,segment_eq_installed A tr N _ (h _ hn)]
  exact periodicPrefix_plateau A N _ (tr.instruction _ (h _ hn)) hn hsn X hX

end VelocityDetection.ChartTrace
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_ChartTraceRouteIsInstalled
attribute [-simp] _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_path _root_.OAI.VelocityDetection.MachineTorus.trace_initial _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.ChartTrace
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators
open ChartRouting
variable (A : RoutingData) (tr : RoutingArray.Trace A) (N : ℕ)

theorem route_is_installed (hN : 0 < N) (h : ∀ n < N, tr.stopped n = false) (s : ℝ) :
    ∃ n : ℕ, ∃ hn : n < N, route A tr N s = path A N n (tr.instruction n (h n hn)) s := by
  by_cases hs : s ≤ 0
  · refine ⟨0,hN,?_⟩
    rw [route_before A tr N hs,← segment_eq_installed A tr N 0 (h 0 hN),
      segment_before A tr N 0 (by simpa using hs)]
  by_cases ht : N ≤ s
  · have hn : N-1 < N := by omega
    refine ⟨N-1,hn,?_⟩
    rw [route_after A tr N ht,← segment_eq_installed A tr N (N-1) (h (N-1) hn),segment_after]
    · rw [Nat.sub_add_cancel hN]
    · have hh : ((N-1:ℕ):ℝ)+1 = N := by exact_mod_cast Nat.sub_add_cancel hN
      rwa [hh]
  have hs0 := le_of_lt (lt_of_not_ge hs)
  have hn : ⌊s⌋₊ < N := (Nat.floor_lt hs0).mpr (lt_of_not_ge ht)
  refine ⟨⌊s⌋₊,hn,?_⟩
  rw [route_eq_segment A tr N _ hn ⟨Nat.floor_le hs0,(Nat.lt_floor_add_one s).le⟩,
    segment_eq_installed A tr N _ (h _ hn)]

theorem route_bounds (hN : 0 < N) (h : ∀ n < N, tr.stopped n = false) (s : ℝ) :
    route A tr N s 0 ∈ Icc (1/4:ℝ) (1/4+1/1024) ∧
    route A tr N s 1 ∈ Icc (1/16:ℝ) (1/2) := by
  obtain ⟨n,hn,he⟩ := route_is_installed A tr N hN h s
  rw [he]
  exact path_bounds A N n _ hn s

theorem route_nonterminal (hN : 0 < N) (h : ∀ n ≤ N, tr.stopped n = false) (s : ℝ) :
    (1/2-1/1024:ℝ) ≤ route A tr N s 1 := by
  obtain ⟨n,hn,he⟩ := route_is_installed A tr N hN (fun n hn => h n hn.le) s
  rw [he]
  apply nonterminal_bounds A N n _ hn
  rw [tr.sign_eq,h (n+1) (by omega)]
  norm_num

theorem packet_support_chart (hN : 0 < N) (h : ∀ n < N, tr.stopped n = false)
    (s : ℝ) (X : Coord 2) (hX : SmoothBump.packet (radius A N) (X-route A tr N s) ≠ 0) :
    X ∈ chartSet := by
  obtain ⟨n,hn,he⟩ := route_is_installed A tr N hN h s
  apply path_neighborhood A N n _ hn s X
  intro i
  have hh : |X i-route A tr N s i| < radius A N :=
    lt_of_not_ge (fun hi => hX (SmoothBump.packet_zero (radius_pos A N) ⟨i,hi⟩))
  rw [he] at hh
  linarith [radius_pos A N]

theorem packet_zero_detector (hN : 0 < N) (h : ∀ n ≤ N, tr.stopped n = false)
    (s : ℝ) (X : Coord 2) (hX : X 1 < 1/8) :
    SmoothBump.packet (radius A N) (X-route A tr N s) = 0 := by
  apply SmoothBump.packet_zero (radius_pos A N)
  refine ⟨1,?_⟩
  have hroute := route_nonterminal A tr N hN h s
  have hR : radius A N ≤ (1/65536:ℝ) := by unfold radius; linarith [scale_small A N]
  change radius A N ≤ |X 1-route A tr N s 1|
  rw [abs_of_neg (by linarith)]
  linarith

end VelocityDetection.ChartTrace
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_PeriodizationSupportDAlong
attribute [-simp] _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.curve_apply _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.restrict_jets _root_.OAI.VelocityDetection.PeriodicMild.driftKernel_apply _root_.OAI.VelocityDetection.PeriodicMild.extend_lowerCurve _root_.OAI.VelocityDetection.PeriodicMild.lowerCurve_apply _root_.OAI.VelocityDetection.PeriodicMild.shortCurve_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothBump.packet_center _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_restrict
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.Periodization
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators
open SpatialCalculus JointCalculus PeriodicSpace
variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem support_dAlong {K : Set (Coord n)} (hK : IsClosed K)
    {f : ℝ → Coord n → E} (hs : ∀ t X, f t X ≠ 0 → X ∈ K)
    (v : ℝ × Coord n) (t : ℝ) (X : Coord n)
    (h : dAlong v (uncurry f) (t,X) ≠ 0) : X ∈ K := by
  by_contra hX
  have hv : ∀ᶠ q : ℝ × Coord n in 𝓝 (t,X), q.2 ∉ K :=
    (hK.isOpen_compl.preimage continuous_snd).mem_nhds hX
  have he : uncurry f =ᶠ[𝓝 (t,X)] 0 := hv.mono (fun q hq => by
    exact not_not.mp (fun hn => hq (hs q.1 q.2 hn)))
  have hz := (eventuallyEq_dAlong v he).eq_of_nhds
  exact h (by simpa [dAlong] using hz)

theorem boundedSupport_dAlong {f : ℝ → Coord n → E} {C : ℝ}
    (hs : ∀ t X, f t X ≠ 0 → ∀ i, |X i| ≤ C)
    (v : ℝ × Coord n) :
    ∀ t X, dAlong v (uncurry f) (t,X) ≠ 0 → ∀ i, |X i| ≤ C := by
  have hK : IsClosed {X : Coord n | ∀ i, |X i| ≤ C} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter (fun i => isClosed_le (continuous_apply i).abs continuous_const)
  exact support_dAlong hK hs v

theorem dAlong_extend {f : ℝ → Coord n → E} {C : ℝ}
    (hf : ContDiff ℝ ∞ (uncurry f))
    (hs : ∀ t X, f t X ≠ 0 → ∀ i, |X i| ≤ C)
    (v : ℝ × Coord n) (t : ℝ) (X : Coord n) :
    dAlong v (uncurry (extend f)) (t,X) =
      extend (fun s Y => dAlong v (uncurry f) (s,Y)) t X := by
  classical
  obtain ⟨N,hN⟩ := exists_nat_gt (‖X‖+C)
  have he : uncurry (extend f) =ᶠ[𝓝 (t,X)]
      (fun q => ∑ k ∈ box (n := n) N, f q.1 (q.2-lattice k)) := by
    have hv : ∀ᶠ q : ℝ × Coord n in 𝓝 (t,X), ‖q.2‖+C < N :=
      (isOpen_lt (continuous_snd.norm.add_const C) continuous_const).mem_nhds hN
    exact hv.mono (fun q hq => extend_finite hs hq q.1)
  rw [(eventuallyEq_dAlong v he).eq_of_nhds,extend_finite (boundedSupport_dAlong hs v) hN t]
  unfold dAlong
  let g : (Fin n → ℤ) → (ℝ × Coord n) → E := fun k q => f q.1 (q.2-lattice k)
  have hg (k : Fin n → ℤ) : ContDiff ℝ ∞ (g k) :=
    hf.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const))
  have hsum : (fun q : ℝ × Coord n => ∑ k ∈ box (n := n) N, f q.1 (q.2-lattice k)) =
      ∑ k ∈ box (n := n) N, g k := by ext q; simp only [Finset.sum_apply,g]
  rw [hsum,fderiv_sum (fun k _ => (hg k).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) (t,X)),sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  have hek : g k = fun q => uncurry f (q + (0,-lattice k)) := by
    funext q
    dsimp [g,uncurry]
    rw [add_zero,sub_eq_add_neg]
  rw [hek,fderiv_comp_add_right]
  simp only [Prod.mk_add_mk,add_zero,sub_eq_add_neg]

theorem deriv_eq_dAlong {f : ℝ → Coord n → E}
    (hf : ContDiff ℝ ∞ (uncurry f)) (t : ℝ) (X : Coord n) :
    deriv (fun s => f s X) t = dAlong (1,0) (uncurry f) (t,X) := by
  have hh := (hf.differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) (t,X)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t X))
  simpa only [comp_def,id_eq,uncurry_apply_pair,dAlong] using hh.deriv

theorem deriv_extend {f : ℝ → Coord n → E} {C : ℝ}
    (hf : ContDiff ℝ ∞ (uncurry f))
    (hs : ∀ t X, f t X ≠ 0 → ∀ i, |X i| ≤ C) (t : ℝ) (X : Coord n) :
    deriv (fun s => extend f s X) t = extend (fun s Y => deriv (fun r => f r Y) s) t X := by
  simp_rw [deriv_eq_dAlong (contDiff_extend hf hs),deriv_eq_dAlong hf]
  exact dAlong_extend hf hs (1,0) t X

theorem spatialD_extend {f : ScalarField n} {C : ℝ}
    (hf : ContDiff ℝ ∞ (uncurry f))
    (hs : ∀ t X, f t X ≠ 0 → ∀ i, |X i| ≤ C) (i : Fin n) :
    spatialD i (extend f) = extend (spatialD i f) := by
  funext t X
  rw [spatialD_eq (contDiff_extend hf hs)]
  have he : spatialD i f = fun s Y => dAlong (0,Pi.single i 1) (uncurry f) (s,Y) :=
    funext (fun s => funext (spatialD_eq hf i s))
  rw [he]
  exact dAlong_extend hf hs (0,Pi.single i 1) t X

theorem boundedSupport_spatialD {f : ScalarField n} {C : ℝ}
    (hf : ContDiff ℝ ∞ (uncurry f))
    (hs : ∀ t X, f t X ≠ 0 → ∀ i, |X i| ≤ C) (i : Fin n) :
    ∀ t X, spatialD i f t X ≠ 0 → ∀ j, |X j| ≤ C := by
  simp_rw [spatialD_eq hf]
  exact boundedSupport_dAlong hs (0,Pi.single i 1)

theorem extend_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → Coord n → E) {C : ℝ}
    (hs : ∀ k ∈ s, ∀ t X, f k t X ≠ 0 → ∀ i, |X i| ≤ C) :
    extend (fun t X => ∑ k ∈ s, f k t X) = fun t X => ∑ k ∈ s, extend (f k) t X := by
  classical
  funext t X
  obtain ⟨N,hN⟩ := exists_nat_gt (‖X‖+C)
  have hsum : ∀ t X, (∑ k ∈ s, f k t X) ≠ 0 → ∀ i, |X i| ≤ C := by
    intro r Y hY
    obtain ⟨k,hk,h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hY
    exact hs k hk r Y h
  rw [extend_finite hsum hN]
  simp_rw [Finset.sum_comm (s := box (n := n) N) (t := s)]
  exact Finset.sum_congr rfl (fun k hk => (extend_finite (hs k hk) hN t).symm)

theorem laplacian_extend {f : ScalarField n} {C : ℝ}
    (hf : ContDiff ℝ ∞ (uncurry f))
    (hs : ∀ t X, f t X ≠ 0 → ∀ i, |X i| ≤ C) :
    laplacian (extend f) = extend (laplacian f) := by
  have hfd (i : Fin n) := TailSpace.Jets.contDiff_uncurry_spatialD hf i
  have hsd (i : Fin n) := boundedSupport_spatialD hf hs i
  have hdd (i : Fin n) : spatialD i (spatialD i (extend f)) =
      extend (spatialD i (spatialD i f)) := by
    rw [spatialD_extend hf hs,spatialD_extend (hfd i) (hsd i)]
  funext t X
  unfold laplacian
  simp_rw [hdd]
  exact congrFun (congrFun (extend_sum Finset.univ (fun i => spatialD i (spatialD i f))
    (fun i _ => boundedSupport_spatialD (hfd i) (hsd i) i)) t) X |>.symm

theorem abs_extend_le {f : ScalarField n} {B : ℝ}
    (hs : ∀ t X, f t X ≠ 0 → ∀ i, X i ∈ Ioo (0:ℝ) 1)
    (hb : ∀ t X, |f t X| ≤ B) (t : ℝ) (X : Coord n) : |extend f t X| ≤ B := by
  let k : Fin n → ℤ := fun i => ⌊X i⌋
  let Y : Coord n := X-lattice k
  have hY : ∀ i, Y i ∈ Icc (0:ℝ) 1 := fun i =>
    ⟨Int.fract_nonneg (X i),(Int.fract_lt_one (X i)).le⟩
  have he : X = Y+lattice k := by dsimp [Y]; abel
  rw [he,extend_add_lattice,extend_eq_chart hs t hY]
  exact hb t Y

theorem extend_periodic_mul (a : ScalarField n) (f : ScalarField n)
    (hp : ∀ t, FactorsThrough (a t) cover) :
    extend (fun t X => a t X*f t X) = fun t X => a t X*extend f t X := by
  funext t X
  have h (k : Fin n → ℤ) : a t (X-lattice k) = a t X := by
    apply hp t
    apply cover_eq_iff.mpr
    refine ⟨-k,?_⟩
    ext i
    simp [lattice,sub_eq_add_neg]
  simp only [extend,h,tsum_mul_left]

end VelocityDetection.Periodization
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_PeriodizationExtendAdd
attribute [-simp] _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothBump.packet_center _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_restrict
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.Periodization
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators
open SpatialCalculus PeriodicSpace
variable {n : ℕ}

theorem extend_add {f g : ScalarField n} {C : ℝ}
    (hf : ∀ t X, f t X ≠ 0 → ∀ i, |X i| ≤ C)
    (hg : ∀ t X, g t X ≠ 0 → ∀ i, |X i| ≤ C) :
    extend (fun t X => f t X+g t X) = fun t X => extend f t X+extend g t X := by
  funext t X
  obtain ⟨N,hN⟩ := exists_nat_gt (‖X‖+C)
  have hs : ∀ t X, f t X+g t X ≠ 0 → ∀ i, |X i| ≤ C := by
    intro t X h
    by_cases hf0 : f t X = 0
    · exact hg t X (by simpa [hf0] using h)
    · exact hf t X hf0
  rw [extend_finite hs hN,extend_finite hf hN,extend_finite hg hN,Finset.sum_add_distrib]

theorem advection_extend {f : ScalarField n} {C : ℝ} (a : VectorField n)
    (hp : ∀ t, FactorsThrough (a t) cover)
    (hf : ContDiff ℝ ∞ (uncurry f))
    (hs : ∀ t X, f t X ≠ 0 → ∀ i, |X i| ≤ C) :
    advection a (extend f) = extend (advection a f) := by
  have hcoeff (i : Fin n) : ∀ t, FactorsThrough (fun X => a t X i) cover := by
    intro t X Y hXY
    exact congrFun (hp t hXY) i
  have hsupport : ∀ i : Fin n, ∀ t X, a t X i*spatialD i f t X ≠ 0 → ∀ j, |X j| ≤ C := by
    intro i t X h
    exact boundedSupport_spatialD hf hs i t X (right_ne_zero_of_mul h)
  funext t X
  unfold advection
  simp_rw [spatialD_extend hf hs]
  rw [congrFun (congrFun (extend_sum Finset.univ
    (fun i => fun t X => a t X i*spatialD i f t X) (fun i _ => hsupport i)) t) X]
  exact Finset.sum_congr rfl (fun i _ =>
    congrFun (congrFun (extend_periodic_mul (fun t X => a t X i) (spatialD i f) (hcoeff i)) t) X |>.symm)

theorem transport_extend {f g : ScalarField n} {C : ℝ} (a : VectorField n)
    (hp : ∀ t, FactorsThrough (a t) cover)
    (hf : ContDiff ℝ ∞ (uncurry f))
    (hs : ∀ t X, f t X ≠ 0 → ∀ i, |X i| ≤ C)
    (heq : ∀ t X, deriv (fun s => f s X) t + advection a f t X = g t X) :
    ∀ t X, deriv (fun s => extend f s X) t + advection a (extend f) t X = extend g t X := by
  have hd : ∀ t X, deriv (fun s => f s X) t ≠ 0 → ∀ i, |X i| ≤ C := by
    simp_rw [deriv_eq_dAlong hf]
    exact boundedSupport_dAlong hs (1,0)
  have ha : ∀ t X, advection a f t X ≠ 0 → ∀ i, |X i| ≤ C := by
    intro t X h
    obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact boundedSupport_spatialD hf hs i t X (right_ne_zero_of_mul hi)
  intro t X
  rw [deriv_extend hf hs,advection_extend a hp hf hs,
    ← congrFun (congrFun (extend_add hd ha) t) X]
  congr 1
  exact funext (fun t => funext (heq t))

end VelocityDetection.Periodization
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_BurstBlock
attribute [-simp] _root_.OAI.VelocityDetection.Effective.ChartRecipe.cast_radius _root_.OAI.VelocityDetection.Effective.ChartRecipe.cast_scale _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_clock _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_initial _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_path _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_weight _root_.OAI.VelocityDetection.Effective.Recipe.eval_packet _root_.OAI.VelocityDetection.MachineTorus.trace_initial _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.BurstBlock
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators
open ChartRouting BurstSchedule Periodization SpatialCalculus BurstCalculus
variable (A : RoutingData) (ν : ℝ)

theorem divergence_field (k : ℕ) (t : ℝ) (X : Coord 2) : divergence (field A ν k) t X = 0 := by
  change divergence (fun s Y => deriv (clock A ν k) s • periodicPrefix A (k+1) (clock A ν k s) Y) t X = 0
  rw [divergence_time_smul,periodicPrefix_divergence,mul_zero]

theorem rawSource_support (q k : ℕ) (c : A.Instruction 0) (hc : A.source 0 c = q)
    (t : ℝ) (X : Coord 2) (h : rawSource A ν q k t X ≠ 0) : X ∈ chartSet := by
  have hpacket : SmoothBump.packet (radius A (k+1)) (X-initial A (k+1) q) ≠ 0 := right_ne_zero_of_mul h
  have he : initial A (k+1) q = path A (k+1) 0 c 0 := by
    rw [path_source A _ _ c (by norm_num),hc]
    rfl
  apply path_neighborhood A (k+1) 0 c (by omega) 0 X
  intro i
  have hh : |X i-initial A (k+1) q i| < radius A (k+1) :=
    lt_of_not_ge (fun hi => hpacket (SmoothBump.packet_zero (radius_pos A (k+1)) ⟨i,hi⟩))
  rw [he] at hh
  linarith [radius_pos A (k+1)]

end VelocityDetection.BurstBlock
end

noncomputable section
namespace VelocityDetection.BurstBlock
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators
open ChartRouting BurstSchedule Periodization SpatialCalculus BurstCalculus
variable (A : RoutingData) (ν : ℝ)
variable (tr : RoutingArray.Trace A)

theorem deriv_center (k : ℕ) (t : ℝ) : deriv (center A ν tr k) t =
    deriv (clock A ν k) t • deriv (ChartTrace.route A tr (k+1)) (clock A ν k t) := by
  exact (((ChartTrace.contDiff_route A tr (k+1)).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) (clock A ν k t)).hasDerivAt.scomp t
    ((contDiff_clock A ν k).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) t).hasDerivAt).deriv

theorem plateau (k : ℕ) (h : ∀ n < k+1, tr.stopped n = false) (t : ℝ) (X : Coord 2)
    (hX : ∀ i, |X i-center A ν tr k t i| ≤ radius A (k+1)) :
    field A ν k t X = deriv (center A ν tr k) t := by
  rw [deriv_center]
  unfold field
  congr 1
  exact ChartTrace.route_plateau A tr (k+1) h (phase_bounds (k+1) _) X hX

theorem packet_transport (k : ℕ) (h : ∀ n < k+1, tr.stopped n = false) (t : ℝ) (X : Coord 2) :
    deriv (fun r => rawPacket A ν tr k r X) t + advection (field A ν k) (rawPacket A ν tr k) t X = 0 :=
  SmoothBump.transport (radius_pos A (k+1)) ((contDiff_center A ν tr k).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))
    (field A ν k) (fun X hX => plateau A ν tr k h t X hX) X

theorem source_match (k : ℕ) (h : tr.stopped 0 = false) (t : ℝ) (X : Coord 2) :
    deriv (weight A ν k) t*rawPacket A ν tr k t X = rawSource A ν (tr.address 0) k t X := by
  rcases weight_source A ν k t with hz | hz
  · simp [hz,rawSource]
  · have hc : center A ν tr k t = initial A (k+1) (tr.address 0) := by
      rw [center,hz,ChartTrace.route_before A tr (k+1) le_rfl]
      simp [ChartTrace.vertex,ChartTrace.height,h,initial]
    simp only [rawPacket,hc,rawSource]

theorem rawReference_transport (k : ℕ) (h : ∀ n < k+1, tr.stopped n = false) (t : ℝ) (X : Coord 2) :
    deriv (fun r => rawReference A ν tr k r X) t + advection (field A ν k) (rawReference A ν tr k) t X =
      rawSource A ν (tr.address 0) k t X := by
  have hdiff : ContDiff ℝ ∞ (fun r => rawPacket A ν tr k r X) :=
    (contDiff_rawPacket A ν tr k).comp (contDiff_id.prodMk contDiff_const)
  change deriv (fun r => weight A ν k r * rawPacket A ν tr k r X) t +
    advection (field A ν k) (fun r Y => weight A ν k r * rawPacket A ν tr k r Y) t X = _
  rw [deriv_fun_mul ((contDiff_weight A ν k).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) t)
    (hdiff.differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) t),advection_time_mul]
  dsimp only
  have hh := packet_transport A ν tr k h t X
  have hm := source_match A ν tr k (h 0 (by omega)) t X
  linear_combination (weight A ν k t) * hh + hm

theorem rawReference_support (k : ℕ) (h : ∀ n < k+1, tr.stopped n = false)
    (t : ℝ) (X : Coord 2) (hX : rawReference A ν tr k t X ≠ 0) : X ∈ chartSet :=
  ChartTrace.packet_support_chart A tr (k+1) (by omega) h _ X (right_ne_zero_of_mul hX)

theorem rawReference_interior (k : ℕ) (h : ∀ n < k+1, tr.stopped n = false) :
    ∀ t X, rawReference A ν tr k t X ≠ 0 → ∀ i, X i ∈ Ioo (0:ℝ) 1 :=
  fun t X hX => chartSet_interior (rawReference_support A ν tr k h t X hX)

theorem rawReference_boundedSupport (k : ℕ) (h : ∀ n < k+1, tr.stopped n = false) :
    ∀ t X, rawReference A ν tr k t X ≠ 0 → ∀ i, |X i| ≤ 1 := by
  intro t X hX i
  have hh := rawReference_interior A ν tr k h t X hX i
  rw [abs_of_pos hh.1]
  exact hh.2.le

@[fun_prop] theorem contDiff_reference (k : ℕ) (h : ∀ n < k+1, tr.stopped n = false) :
    ContDiff ℝ ∞ (uncurry (reference A ν tr k)) :=
  contDiff_extend (contDiff_rawReference A ν tr k) (rawReference_boundedSupport A ν tr k h)

theorem reference_periodic (k : ℕ) (t : ℝ) :
    FactorsThrough (reference A ν tr k t) PeriodicSpace.cover := periodic_extend _ _

theorem reference_transport (k : ℕ) (h : ∀ n < k+1, tr.stopped n = false) (t : ℝ) (X : Coord 2) :
    deriv (fun r => reference A ν tr k r X) t + advection (field A ν k) (reference A ν tr k) t X =
      source A ν (tr.address 0) k t X :=
  transport_extend (field A ν k) (field_periodic A ν k) (contDiff_rawReference A ν tr k)
    (rawReference_boundedSupport A ν tr k h) (rawReference_transport A ν tr k h) t X

end VelocityDetection.BurstBlock
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_SpatialCalculusPartialDSub
attribute [-instance] _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets _root_.OAI.VelocityDetection.TailSpace.instCompleteSpaceSubtypeProdZeroAtInftyContinuousMapCoordRealAEEqFunVolumeMemAddSubgroupLpOfNatENNRealSubmoduleCompatible
attribute [-simp] _root_.OAI.VelocityDetection.Cylinder.join_split _root_.OAI.VelocityDetection.HeatKernels.integral_kernel _root_.OAI.VelocityDetection.HeatKernels.integral_normal _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothBump.packet_center _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.entry_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.TailSpace.Jets.glue_value _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_add _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.heat_zero _root_.OAI.VelocityDetection.TailSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.TailSpace.Jets.norm_translate _root_.OAI.VelocityDetection.TailSpace.Jets.productL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrictL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_entry _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_product _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_restrict _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_add _root_.OAI.VelocityDetection.TailSpace.Jets.translate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.translate_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_zero _root_.OAI.VelocityDetection.TailSpace.Jets.value_add _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSupportedCurve _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.TailSpace.Jets.value_product _root_.OAI.VelocityDetection.TailSpace.Jets.value_smul _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.TailSpace.eval_apply _root_.OAI.VelocityDetection.TailSpace.mul_apply _root_.OAI.VelocityDetection.TailSpace.norm_translate _root_.OAI.VelocityDetection.TailSpace.ofCompact_apply _root_.OAI.VelocityDetection.TailSpace.toC0_apply _root_.OAI.VelocityDetection.TailSpace.toL1_apply _root_.OAI.VelocityDetection.TailSpace.translate_add _root_.OAI.VelocityDetection.TailSpace.translate_apply _root_.OAI.VelocityDetection.TailSpace.translate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.SpatialCalculus
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators

theorem partialD_sub {n : ℕ} (i : Fin n) {f g : Coord n → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    partialD i (fun X => f X - g X) = fun X => partialD i f X - partialD i g X := by
  funext X
  change partialD i (f - g) X = partialD i f X - partialD i g X
  simp only [partialD_eq_fderiv i (hf.sub hg), partialD_eq_fderiv i hf, partialD_eq_fderiv i hg]
  rw [fderiv_sub (hf X) (hg X)]
  rfl

theorem laplacian_sub {n : ℕ} {f g : Coord n → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (X : Coord n) :
    laplacian (fun _ Y => f Y - g Y) 0 X =
      laplacian (fun _ => f) 0 X - laplacian (fun _ => g) 0 X := by
  change (∑ i : Fin n, partialD i (partialD i (fun Y => f Y - g Y)) X) = _
  simp_rw [partialD_sub _ (hf.differentiable (by norm_num)) (hg.differentiable (by norm_num))]
  simp_rw [partialD_sub _ ((contDiff_partialD _ hf).differentiable (by norm_num))
    ((contDiff_partialD _ hg).differentiable (by norm_num)), Finset.sum_sub_distrib]
  rfl

end VelocityDetection.SpatialCalculus
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_PeriodicComparison
attribute [-simp] _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.curve_apply _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.restrict_jets _root_.OAI.VelocityDetection.PeriodicMild.driftKernel_apply _root_.OAI.VelocityDetection.PeriodicMild.extend_lowerCurve _root_.OAI.VelocityDetection.PeriodicMild.lowerCurve_apply _root_.OAI.VelocityDetection.PeriodicMild.shortCurve_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothBump.packet_center _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_restrict
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.PeriodicComparison
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators
open PeriodicSpace ParabolicComparison

theorem nonnegative {n : ℕ} {ν T : ℝ} {a : VectorField n} {ρ : ScalarField n}
    (hν : 0 ≤ ν) (_hT : 0 ≤ T) (hρ : ContDiff ℝ 2 (uncurry ρ))
    (hp : ∀ t, FactorsThrough (ρ t) cover)
    (heq : ∀ t ∈ Icc (0:ℝ) T, ∀ X,
      ν * laplacian ρ t X ≤ deriv (fun s => ρ s X) t + advection a ρ t X)
    (hinit : ∀ X, 0 ≤ ρ 0 X) : ∀ t ∈ Icc (0:ℝ) T, ∀ X, 0 ≤ ρ t X := by
  intro t ht X
  by_contra hneg
  have hvneg : ρ t X < 0 := lt_of_not_ge hneg
  let ε : ℝ := -ρ t X / (2 * (1+t))
  have hε : 0 < ε := div_pos (neg_pos.mpr hvneg) (by linarith [ht.1])
  have hmul : ε * (1+t) = -ρ t X / 2 := by
    dsimp [ε]
    field_simp [show (1+t : ℝ) ≠ 0 by linarith [ht.1]]
  let q : ℝ → compatible n := fun r => ofPeriodic (ρ r)
    (hρ.continuous.comp (continuous_const.prodMk continuous_id)) (hp r)
  have hq : Continuous q := continuous_ofPeriodic_curve hρ.continuous hp
  have hqval (r : ℝ) (Y : Coord n) : q r (cover Y) = ρ r Y :=
    realLift_ofPeriodic (ρ r) (hρ.continuous.comp (continuous_const.prodMk continuous_id)) (hp r) Y
  let v : ℝ × Torus n → ℝ := fun p => q p.1 p.2 + ε * (1+p.1)
  have hv : Continuous v := by
    exact (continuous_eval.comp ((hq.comp continuous_fst).prodMk continuous_snd)).add
      (continuous_const.mul (continuous_const.add continuous_fst))
  have hcompact : IsCompact (Icc (0:ℝ) t ×ˢ (univ : Set (Torus n))) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨p, hpmem, hmin⟩ := hcompact.exists_isMinOn
    ⟨(0,cover X), ⟨⟨le_refl _,ht.1⟩,mem_univ _⟩⟩ hv.continuousOn
  obtain ⟨Y, hY⟩ := cover_surjective n p.2
  have hpneg : v p < 0 := by
    have hle := hmin (a := (t,cover X)) ⟨⟨ht.1,le_refl _⟩,mem_univ (cover X)⟩
    change v p ≤ q t (cover X) + ε * (1+t) at hle
    rw [hqval, hmul] at hle
    linarith
  have hp0 : 0 < p.1 := by
    by_contra hn
    have hz : p.1 = 0 := le_antisymm (not_lt.mp hn) hpmem.1.1
    have hh := hinit Y
    have he : v p = ρ 0 Y + ε := by
      change q p.1 p.2 + ε * (1+p.1) = _
      rw [hz, ← hY, hqval]
      ring
    rw [he] at hpneg
    linarith
  have hminX : ∀ Z, ρ p.1 Y ≤ ρ p.1 Z := by
    intro Z
    have hh := hmin (a := (p.1,cover Z)) ⟨hpmem.1,mem_univ _⟩
    change q p.1 p.2 + ε*(1+p.1) ≤ q p.1 (cover Z) + ε*(1+p.1) at hh
    rw [← hY, hqval, hqval] at hh
    linarith
  obtain ⟨hgrad, hlap⟩ := spatial_minimum
    (hρ.continuous.comp (continuous_const.prodMk continuous_id)) hminX
  have hadv : advection a ρ p.1 Y = 0 := by
    simp only [advection, hgrad, mul_zero, Finset.sum_const_zero]
  have htime : HasDerivAt (fun s => ρ s Y + ε*(1+s))
      (deriv (fun s => ρ s Y) p.1 + ε) p.1 := by
    have hd : Differentiable ℝ (fun s => ρ s Y) :=
      (hρ.comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num)
    have heps := (((hasDerivAt_const p.1 (1:ℝ)).add (hasDerivAt_id p.1)).const_mul ε)
    simpa only [Pi.add_def, id_eq, zero_add, mul_one] using (hd p.1).hasDerivAt.add heps
  have htimemin : ∀ s ∈ Icc 0 p.1, ρ p.1 Y + ε*(1+p.1) ≤ ρ s Y + ε*(1+s) := by
    intro s hs
    have hh := hmin (a := (s,cover Y)) ⟨⟨hs.1,hs.2.trans hpmem.1.2⟩,mem_univ _⟩
    change q p.1 p.2 + ε*(1+p.1) ≤ q s (cover Y) + ε*(1+s) at hh
    rwa [← hY, hqval, hqval] at hh
  have hnonpos := deriv_nonpos_at_past_min hp0 htime htimemin
  have hpde := heq p.1 ⟨hp0.le,hpmem.1.2.trans ht.2⟩ Y
  rw [hadv] at hpde
  nlinarith [mul_nonneg hν hlap]

end VelocityDetection.PeriodicComparison
end

noncomputable section
namespace VelocityDetection.PeriodicComparison
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators
open PeriodicSpace SpatialCalculus

theorem residual_sub {n : ℕ} (ν : ℝ) (a : VectorField n) {ρ σ : ScalarField n}
    (hρ : ContDiff ℝ 2 (uncurry ρ)) (hσ : ContDiff ℝ 2 (uncurry σ)) (t : ℝ) (X : Coord n) :
    residual ν a (fun s Y => ρ s Y - σ s Y) t X = residual ν a ρ t X - residual ν a σ t X := by
  have hρt : ContDiff ℝ 2 (fun s => ρ s X) := hρ.comp (contDiff_id.prodMk contDiff_const)
  have hσt : ContDiff ℝ 2 (fun s => σ s X) := hσ.comp (contDiff_id.prodMk contDiff_const)
  have hρx : ContDiff ℝ 2 (ρ t) := hρ.comp (contDiff_const.prodMk contDiff_id)
  have hσx : ContDiff ℝ 2 (σ t) := hσ.comp (contDiff_const.prodMk contDiff_id)
  have hadv : advection a (fun s Y => ρ s Y - σ s Y) t X =
      advection a ρ t X - advection a σ t X := by
    change (∑ i : Fin n, a t X i * partialD i (fun Y => ρ t Y - σ t Y) X) = _
    simp_rw [partialD_sub _ (hρx.differentiable (by norm_num))
      (hσx.differentiable (by norm_num)), mul_sub, Finset.sum_sub_distrib]
    rfl
  have hlap := laplacian_sub hρx hσx X
  change laplacian (fun s Y => ρ s Y-σ s Y) t X = laplacian ρ t X - laplacian σ t X at hlap
  simp only [residual, deriv_fun_sub (hρt.differentiable (by norm_num) t)
    (hσt.differentiable (by norm_num) t), hadv, hlap]
  ring

theorem comparison {n : ℕ} {ν T : ℝ} {a : VectorField n} {ρ σ : ScalarField n}
    (hν : 0 ≤ ν) (hT : 0 ≤ T)
    (hρ : ContDiff ℝ 2 (uncurry ρ)) (hσ : ContDiff ℝ 2 (uncurry σ))
    (hpρ : ∀ t, FactorsThrough (ρ t) cover) (hpσ : ∀ t, FactorsThrough (σ t) cover)
    (heq : ∀ t ∈ Icc (0:ℝ) T, ∀ X, residual ν a ρ t X ≤ residual ν a σ t X)
    (hinit : ∀ X, ρ 0 X ≤ σ 0 X) :
    ∀ t ∈ Icc (0:ℝ) T, ∀ X, ρ t X ≤ σ t X := by
  have hp : ∀ t, FactorsThrough (fun X => σ t X - ρ t X) cover := by
    intro t X Y hXY
    change σ t X - ρ t X = σ t Y - ρ t Y
    rw [hpσ t hXY,hpρ t hXY]
  have he : ∀ t ∈ Icc (0:ℝ) T, ∀ X,
      ν * laplacian (fun s Y => σ s Y - ρ s Y) t X ≤
        deriv (fun s => σ s X - ρ s X) t + advection a (fun s Y => σ s Y - ρ s Y) t X := by
    intro t ht X
    have hh : 0 ≤ residual ν a (fun s Y => σ s Y - ρ s Y) t X := by
      rw [residual_sub ν a hσ hρ]
      exact sub_nonneg.mpr (heq t ht X)
    exact sub_nonneg.mp hh
  have hh := nonnegative hν hT (hσ.sub hρ) hp he (fun X => sub_nonneg.mpr (hinit X))
  exact fun t ht X => sub_nonneg.mp (hh t ht X)

theorem residual_timeConstant {n : ℕ} (ν : ℝ) (a : VectorField n) (B : ℝ → ℝ)
    (t : ℝ) (X : Coord n) : residual ν a (fun s _ => B s) t X = deriv B t := by
  simp [residual, advection, laplacian, spatialD]

theorem abs_le_barrier {n : ℕ} {ν T : ℝ} {a : VectorField n} {ρ : ScalarField n}
    {B : ℝ → ℝ} (hν : 0 ≤ ν) (hT : 0 ≤ T)
    (hρ : ContDiff ℝ 2 (uncurry ρ)) (hpρ : ∀ t, FactorsThrough (ρ t) cover)
    (hB : ContDiff ℝ 2 B)
    (heq : ∀ t ∈ Icc (0:ℝ) T, ∀ X, |residual ν a ρ t X| ≤ deriv B t)
    (hinit : ∀ X, |ρ 0 X| ≤ B 0) :
    ∀ t ∈ Icc (0:ℝ) T, ∀ X, |ρ t X| ≤ B t := by
  have hbc : ContDiff ℝ 2 (fun p : ℝ × Coord n => B p.1) := hB.comp contDiff_fst
  have hpB : ∀ t, FactorsThrough (fun _ : Coord n => B t) cover := fun _ _ _ _ => rfl
  have upper := comparison (σ := fun s _ => B s) hν hT hρ hbc hpρ hpB
    (fun t ht X => by rw [residual_timeConstant]; exact (abs_le.mp (heq t ht X)).2)
    (fun X => (abs_le.mp (hinit X)).2)
  have hz : ContDiff ℝ 2 (fun _ : ℝ × Coord n => (0:ℝ)) := contDiff_const
  have hneg : ∀ t X, residual ν a (fun s Y => -ρ s Y) t X = -residual ν a ρ t X := by
    intro t X
    have hh := residual_sub (ρ := fun _ _ => 0) ν a hz hρ t X
    simpa [residual_timeConstant] using hh
  have hnρ : ContDiff ℝ 2 (fun p : ℝ × Coord n => -ρ p.1 p.2) := hρ.neg
  have hnp : ∀ t, FactorsThrough (fun X => -ρ t X) cover := by
    intro t X Y hXY
    change -ρ t X = -ρ t Y
    rw [hpρ t hXY]
  have lower := comparison (ρ := fun s Y => -ρ s Y) (σ := fun s _ => B s) hν hT hnρ hbc hnp hpB
    (fun t ht X => by rw [hneg, residual_timeConstant]; linarith [(abs_le.mp (heq t ht X)).1])
    (fun X => by linarith [(abs_le.mp (hinit X)).1])
  intro t ht X
  exact abs_le.mpr ⟨by linarith [lower t ht X],upper t ht X⟩

theorem diffusion_error {n : ℕ} {ν T : ℝ} {a : VectorField n} {ρ ψ g : ScalarField n}
    {B : ℝ → ℝ} (hν : 0 ≤ ν) (hT : 0 ≤ T)
    (hρ : ContDiff ℝ 2 (uncurry ρ)) (hψ : ContDiff ℝ 2 (uncurry ψ))
    (hpρ : ∀ t, FactorsThrough (ρ t) cover) (hpψ : ∀ t, FactorsThrough (ψ t) cover)
    (hB : ContDiff ℝ 2 B)
    (hρeq : ∀ t ∈ Icc (0:ℝ) T, ∀ X, residual ν a ρ t X = g t X)
    (hψeq : ∀ t ∈ Icc (0:ℝ) T, ∀ X,
      deriv (fun s => ψ s X) t + advection a ψ t X = g t X)
    (hlap : ∀ t ∈ Icc (0:ℝ) T, ∀ X, ν * |laplacian ψ t X| ≤ deriv B t)
    (hinit : ∀ X, |ρ 0 X - ψ 0 X| ≤ B 0) :
    ∀ t ∈ Icc (0:ℝ) T, ∀ X, |ρ t X - ψ t X| ≤ B t := by
  have hp : ∀ t, FactorsThrough (fun X => ρ t X - ψ t X) cover := by
    intro t X Y hXY
    change ρ t X - ψ t X = ρ t Y - ψ t Y
    rw [hpρ t hXY,hpψ t hXY]
  apply abs_le_barrier (a := a) (ρ := fun s Y => ρ s Y - ψ s Y) hν hT (hρ.sub hψ) hp hB _ hinit
  intro t ht X
  rw [residual_sub ν a hρ hψ, hρeq t ht X]
  dsimp only [residual]
  rw [hψeq t ht X]
  have he : g t X - (g t X - ν * laplacian ψ t X) = ν * laplacian ψ t X := by ring
  rw [he,abs_mul,abs_of_nonneg hν]
  exact hlap t ht X

end VelocityDetection.PeriodicComparison
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_PeriodizationSupportSpatialD
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.Periodization
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators
open JointCalculus SpatialCalculus

theorem support_spatialD {n : ℕ} {K : Set (Coord n)} (hK : IsClosed K)
    {f : ScalarField n} (hf : ContDiff ℝ ∞ (uncurry f))
    (hs : ∀ t X, f t X ≠ 0 → X ∈ K) (i : Fin n) :
    ∀ t X, spatialD i f t X ≠ 0 → X ∈ K := by
  simp_rw [spatialD_eq hf]
  exact support_dAlong hK hs (0,Pi.single i 1)

theorem support_laplacian {n : ℕ} {K : Set (Coord n)} (hK : IsClosed K)
    {f : ScalarField n} (hf : ContDiff ℝ ∞ (uncurry f))
    (hs : ∀ t X, f t X ≠ 0 → X ∈ K) :
    ∀ t X, laplacian f t X ≠ 0 → X ∈ K := by
  intro t X h
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact support_spatialD hK (TailSpace.Jets.contDiff_uncurry_spatialD hf i)
    (support_spatialD hK hf hs i) i t X hi

end VelocityDetection.Periodization
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_BurstBlockRawReferenceLaplacian
attribute [-simp] _root_.OAI.VelocityDetection.Effective.ChartRecipe.cast_radius _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_clock _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_duration _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_localTime _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_weight _root_.OAI.VelocityDetection.Effective.Recipe.eval_packet _root_.OAI.VelocityDetection.MachineTorus.trace_initial _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.BurstBlock
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators
open ChartRouting BurstSchedule BurstCalculus Periodization SpatialCalculus
variable (A : RoutingData) (ν : ℝ) (tr : RoutingArray.Trace A)

theorem rawReference_laplacian (k : ℕ) (t : ℝ) (X : Coord 2) :
    laplacian (rawReference A ν tr k) t X = weight A ν k t*
      laplacian (fun _ Y => SmoothBump.packet (radius A (k+1)) Y) t (X-center A ν tr k t) := by
  change laplacian (fun s Y => weight A ν k s * rawPacket A ν tr k s Y) t X = _
  rw [laplacian_time_mul]
  exact congrArg (fun z => weight A ν k t*z)
    (laplacian_translate (fun _ Y => SmoothBump.packet (radius A (k+1)) Y) (center A ν tr k) t X)

theorem rawReference_laplacian_bound (k : ℕ) (t : ℝ) (X : Coord 2) :
    |laplacian (rawReference A ν tr k) t X| ≤ lapBound A k := by
  rw [rawReference_laplacian,abs_mul,abs_of_nonneg (show 0 ≤ weight A ν k t from (amplitude_bounds _).1)]
  exact (mul_le_mul (amplitude_bounds _).2
    (SmoothBump.laplacian_bound (radius_pos A (k+1)) t _) (abs_nonneg _)
    (by norm_num)).trans_eq (one_mul _)

theorem reference_laplacian_bound (k : ℕ) (h : ∀ n < k+1, tr.stopped n = false)
    (t : ℝ) (X : Coord 2) : |laplacian (reference A ν tr k) t X| ≤ lapBound A k := by
  change |laplacian (Periodization.extend (rawReference A ν tr k)) t X| ≤ _
  rw [laplacian_extend (contDiff_rawReference A ν tr k) (rawReference_boundedSupport A ν tr k h)]
  exact abs_extend_le (fun t X hX => chartSet_interior (support_laplacian isClosed_Icc
    (contDiff_rawReference A ν tr k) (rawReference_support A ν tr k h) t X hX))
    (rawReference_laplacian_bound A ν tr k) t X

theorem reference_laplacian_zero (k : ℕ) (h : ∀ n < k+1, tr.stopped n = false)
    {t : ℝ} (ht : localTime A ν k t ≤ 0 ∨ 1 ≤ localTime A ν k t) (X : Coord 2) :
    laplacian (reference A ν tr k) t X = 0 := by
  have hw : weight A ν k t = 0 := by
    rcases ht with h | h
    · exact amplitude_before h
    · exact amplitude_after h
  change laplacian (Periodization.extend (rawReference A ν tr k)) t X = _
  rw [laplacian_extend (contDiff_rawReference A ν tr k) (rawReference_boundedSupport A ν tr k h)]
  simp only [Periodization.extend,rawReference_laplacian,hw,zero_mul,tsum_zero]

theorem reference_laplacian_barrier (hν : 0 ≤ ν) (k : ℕ) (h : ∀ n < k+1, tr.stopped n = false)
    (t : ℝ) (X : Coord 2) :
    ν*|laplacian (reference A ν tr k) t X| ≤ deriv (barrier A ν k) t := by
  by_cases ht : localTime A ν k t ∈ Icc (0:ℝ) 1
  · exact (mul_le_mul_of_nonneg_left (reference_laplacian_bound A ν tr k h t X) hν).trans
      (barrier_deriv_large A ν hν k ht)
  · have hh : localTime A ν k t ≤ 0 ∨ 1 ≤ localTime A ν k t := by
      rcases lt_or_ge (localTime A ν k t) 0 with h | h
      · exact Or.inl h.le
      · exact Or.inr (le_of_lt (lt_of_not_ge (fun h' => ht ⟨h,h'⟩)))
    rw [reference_laplacian_zero A ν tr k h hh X,abs_zero,mul_zero]
    exact barrier_deriv_nonneg A ν hν k t

theorem reference_zero (k : ℕ) {t : ℝ}
    (ht : localTime A ν k t ≤ 0 ∨ 1 ≤ localTime A ν k t) : reference A ν tr k t = 0 := by
  have hw : weight A ν k t = 0 := by
    rcases ht with h | h
    · exact amplitude_before h
    · exact amplitude_after h
  funext X
  change (∑' j : Fin 2 → ℤ, weight A ν k t*rawPacket A ν tr k t (X-Periodization.lattice j)) = 0
  simp only [hw,zero_mul,tsum_zero]

theorem reference_center (k : ℕ) (h : ∀ n < k+1, tr.stopped n = false) (t : ℝ) :
    reference A ν tr k t (center A ν tr k t) = weight A ν k t := by
  have hbounds := ChartTrace.route_bounds A tr (k+1) (by omega) h (clock A ν k t)
  change center A ν tr k t 0 ∈ Icc (1/4:ℝ) (1/4+1/1024) ∧
    center A ν tr k t 1 ∈ Icc (1/16:ℝ) (1/2) at hbounds
  have hX : ∀ i, center A ν tr k t i ∈ Icc (0:ℝ) 1 := by
    intro i
    fin_cases i
    · exact ⟨(by norm_num : (0:ℝ) ≤ 1/4).trans hbounds.1.1, hbounds.1.2.trans (by norm_num)⟩
    · exact ⟨(by norm_num : (0:ℝ) ≤ 1/16).trans hbounds.2.1, hbounds.2.2.trans (by norm_num)⟩
  unfold reference
  rw [extend_eq_chart (rawReference_interior A ν tr k h) t hX]
  simp [rawReference,rawPacket]

theorem reference_zero_detector (k : ℕ) (h : ∀ n ≤ k+1, tr.stopped n = false)
    (t : ℝ) {X : Coord 2} (hX : ∀ i, X i ∈ Icc (0:ℝ) 1) (hY : X 1 < 1/8) :
    reference A ν tr k t X = 0 := by
  unfold reference
  rw [extend_eq_chart (rawReference_interior A ν tr k (fun n hn => h n hn.le)) t hX]
  change weight A ν k t * SmoothBump.packet _ (X-ChartTrace.route A tr (k+1) _) = 0
  rw [ChartTrace.packet_zero_detector A tr (k+1) (by omega) h _ X hY,mul_zero]

end VelocityDetection.BurstBlock
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_PeriodicEvaluation
attribute [-simp] _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.curve_apply _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.restrict_jets _root_.OAI.VelocityDetection.PeriodicMild.extend_lowerCurve _root_.OAI.VelocityDetection.PeriodicMild.lowerCurve_apply _root_.OAI.VelocityDetection.PeriodicMild.shortCurve_apply _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothBump.packet_center _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_restrict
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.PeriodicSpace.Jets
open Set Function Filter MeasureTheory
open scoped Topology ContDiff ZeroAtInfty BigOperators
open PeriodicMild

theorem continuous_uncurry_value {a : ℕ} {J : ℝ → compatibleJets 2 a}
    (hJ : Continuous J) : Continuous (fun p : ℝ × Coord 2 => value (J p.1) p.2) := by
  let L : compatibleJets 2 a →L[ℝ] PeriodicSpace.compatible 2 :=
    LinearMap.mkContinuous
      { toFun := fun J : compatibleJets 2 a => entry J 0 (Nat.zero_le a) Fin.elim0
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
      1 (fun J => by
        change ‖entry J 0 (Nat.zero_le a) Fin.elim0‖ ≤ 1 * ‖J‖
        rw [one_mul]; exact norm_entry_le _ _ _ _)
  have hb : Continuous (fun t : ℝ => PeriodicSpace.realLift (L (J t))) :=
    PeriodicSpace.realLiftLI.continuous.comp (L.continuous.comp hJ)
  exact (hb.comp continuous_fst).eval continuous_snd

theorem hasDerivAt_value_curve {a : ℕ} {J : ℝ → compatibleJets 2 a}
    {J' : compatibleJets 2 a} {t : ℝ} (hJ : HasDerivAt J J' t) (X : Coord 2) :
    HasDerivAt (fun r => value (J r) X) (value J' X) t := by
  have he : HasFDerivAt (evaluate X : compatibleJets 2 a →L[ℝ] ℝ)
      (evaluate X) (J t) :=
    ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := compatibleJets 2 a) (F := ℝ) (evaluate X)
  exact HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (F := compatibleJets 2 a) (E := ℝ)
    (l := evaluate X) (l' := evaluate X) t he hJ

theorem contDiff_uncurry_value (a : ℕ) {J : ℝ → compatibleJets 2 a}
    (hJ : ContDiff ℝ a J) : ContDiff ℝ a (fun p : ℝ × Coord 2 => value (J p.1) p.2) := by
  induction a with
  | zero => exact contDiff_zero.mpr (continuous_uncurry_value hJ.continuous)
  | succ a ih =>
    have hdc : ContDiff ℝ a (deriv J) := hJ.deriv'
    have hvT : ContDiff ℝ a (fun p : ℝ × Coord 2 => value (deriv J p.1) p.2) := by
      have hl : ContDiff ℝ a (fun t : ℝ => restrict (Nat.le_succ a) (deriv J t)) :=
        (restrictL (n := 2) (Nat.le_succ a)).contDiff.comp hdc
      simpa only [restrict_value] using ih hl
    have hJ' : ContDiff ℝ a J := hJ.of_le (by exact_mod_cast Nat.le_succ a)
    have hvX (i : Fin 2) :
        ContDiff ℝ a (fun p : ℝ × Coord 2 => value (differentiate i (J p.1)) p.2) :=
      ih ((differentiateL (n := 2) (a := a) i).contDiff.comp hJ')
    let dT : ℝ → Coord 2 → ℝ →L[ℝ] ℝ := fun t X =>
      (1 : ℝ →L[ℝ] ℝ).smulRight (value (deriv J t) X)
    let dX : ℝ → Coord 2 → Coord 2 →L[ℝ] ℝ := fun t X =>
      firstGradient (fun i => differentiate i (J t)) X
    have hT : ContDiff ℝ a (uncurry dT) :=
      (ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1).contDiff.comp hvT
    have hX : ContDiff ℝ a (uncurry dX) := by
      change ContDiff ℝ a (fun p : ℝ × Coord 2 =>
        ∑ i : Fin 2, value (differentiate i (J p.1)) p.2 •
          (ContinuousLinearMap.proj i : Coord 2 →L[ℝ] ℝ))
      apply ContDiff.sum
      intro i _
      exact (hvX i).smul contDiff_const
    have hD : ContDiff ℝ a (fun p : ℝ × Coord 2 => (dT p.1 p.2).coprod (dX p.1 p.2)) := by
      apply contDiff_clm_apply_iff.mpr
      intro v
      change ContDiff ℝ a (fun p : ℝ × Coord 2 => dT p.1 p.2 v.1 + dX p.1 p.2 v.2)
      exact (hT.clm_apply contDiff_const).add (hX.clm_apply contDiff_const)
    apply contDiff_succ_iff_hasFDerivAt.mpr
    refine ⟨fun p : ℝ × Coord 2 => (dT p.1 p.2).coprod (dX p.1 p.2), hD, ?_⟩
    intro p
    apply HasStrictFDerivAt.hasFDerivAt
    apply hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (E₁ := ℝ) (E₂ := Coord 2)
      (F := ℝ) (f := fun t X => value (J t) X) (f₁ := dT) (f₂ := dX)
    · apply Eventually.of_forall
      intro r
      exact (hasDerivAt_value_curve ((hJ.differentiable (by simp) r.1).hasDerivAt) r.2).hasFDerivAt
    · apply Eventually.of_forall
      intro r
      exact hasFDerivAt_value (J r.1) r.2
    · exact hT.continuous.continuousAt
    · exact hX.continuous.continuousAt

end VelocityDetection.PeriodicSpace.Jets
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_HistoryRoutingTrace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.HistoryRouting
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
open scoped Topology ContDiff BigOperators ZeroAtInfty
open Set Function
open Stacks
variable {N b : ℕ} (hN : 0 < N) (hb : 0 < b)
  (table : Fin N → Fin b → Option (Rule (Fin N) b))
  (m : ℕ) (c₀ : Stacks.Configuration (Fin N))
  (hc₀ : c₀.leftStack < capacity b (m + 1) 0 ∧ c₀.rightStack < capacity b (m + 1) 0)

theorem trace_stops_iff : (trace hN hb table m c₀ hc₀).Stops ↔ History.Halts hb table c₀ := by
  simp only [RoutingArray.Trace.Stops, trace, Option.isNone_iff_eq_none, History.orbit_tape,
    History.Halts]

end VelocityDetection.HistoryRouting
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_Prelude
attribute [-simp] _root_.OAI.VelocityDetection.Effective.ArrayRecipe.eval_path _root_.OAI.VelocityDetection.Effective.ArrayRecipe.eval_sign _root_.OAI.VelocityDetection.Effective.ChartRecipe.cast_radius _root_.OAI.VelocityDetection.Effective.ChartRecipe.cast_scale _root_.OAI.VelocityDetection.Effective.ChartRecipe.cast_targetHeight _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_clock _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_duration _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_initial _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_localTime _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_path _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_weight _root_.OAI.VelocityDetection.History.config_activeOf _root_.OAI.VelocityDetection.HistoryRouting.abs_sign _root_.OAI.VelocityDetection.TapeCodes.config_init _root_.OAI.VelocityDetection.TapeCodes.tape_read
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.Prelude
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
open Stacks
variable {N b : ℕ} (hb : 0 < b)
  (table : Fin N → Fin b → Option (Rule (Fin N) b)) (q₀ : Fin N)

theorem lookup_embed (c : Configuration (Fin N)) :
    lookup hb (table' table q₀) (embed c) = (lookup hb table c).map rule := by
  simp [lookup, embed]

theorem lookup_initial (x y : ℕ) :
    (lookup hb (table' table q₀) (initial (N := N) x y)).isSome := by
  simp only [lookup, initial, table_last, Option.isSome_some]

theorem next_initial (x y : ℕ) :
    next hb (table' table q₀) (initial (N := N) x y) = embed ⟨q₀, x, y⟩ := by
  have hm : y % b ≤ y := Nat.mod_le y b
  simp only [next, lookup, initial, table_last, Option.elim_some, applyRule, Stacks.update, embed]
  congr 1
  omega

theorem next_embed (c : Configuration (Fin N)) :
    next hb (table' table q₀) (embed c) = embed (next hb table c) := by
  simp only [next, lookup_embed]
  cases h : lookup hb table c <;> rfl

theorem orbit_initial (x y n : ℕ) :
    orbit hb (table' table q₀) (initial (N := N) x y) (n + 1) =
      embed (orbit hb table ⟨q₀, x, y⟩ n) := by
  induction n with
  | zero => exact next_initial hb table q₀ x y
  | succ n ih => rw [orbit_succ, ih, next_embed, orbit_succ]

theorem halts_initial (x y : ℕ) :
    History.Halts hb (table' table q₀) (initial (N := N) x y) ↔
      History.Halts hb table ⟨q₀, x, y⟩ := by
  constructor
  · rintro ⟨n, hn⟩
    cases n with
    | zero =>
      have hi := lookup_initial hb table q₀ x y
      simp only [orbit_zero] at hn
      simp only [hn, Option.isSome_none, Bool.false_eq_true] at hi
    | succ n =>
      rw [orbit_initial, lookup_embed, Option.map_eq_none_iff] at hn
      exact ⟨n, hn⟩
  · rintro ⟨n, hn⟩
    refine ⟨n + 1, ?_⟩
    rw [orbit_initial, lookup_embed, hn, Option.map_none]

end VelocityDetection.Prelude
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_StacksOptionStep
attribute [-simp] _root_.OAI.VelocityDetection.Effective.ArrayRecipe.eval_path _root_.OAI.VelocityDetection.Effective.ArrayRecipe.eval_sign _root_.OAI.VelocityDetection.Effective.ChartRecipe.cast_radius _root_.OAI.VelocityDetection.Effective.ChartRecipe.cast_scale _root_.OAI.VelocityDetection.Effective.ChartRecipe.cast_targetHeight _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_clock _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_duration _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_initial _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_localTime _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_path _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_weight _root_.OAI.VelocityDetection.History.config_activeOf _root_.OAI.VelocityDetection.HistoryRouting.abs_sign _root_.OAI.VelocityDetection.Prelude.applyRule_embed _root_.OAI.VelocityDetection.Prelude.table_cast _root_.OAI.VelocityDetection.Prelude.table_last _root_.OAI.VelocityDetection.TapeCodes.config_init _root_.OAI.VelocityDetection.TapeCodes.tape_read
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.Stacks
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
variable {N b : ℕ} (hb : 0 < b) (table : Fin N → Fin b → Option (Rule (Fin N) b))

theorem optionStep_none (c : Configuration (Fin N)) :
    optionStep hb table c = none ↔ lookup hb table c = none := Option.map_eq_none_iff

theorem next_eq_of_optionStep {c d : Configuration (Fin N)}
    (h : optionStep hb table c = some d) : next hb table c = d := by
  unfold optionStep at h
  cases hl : lookup hb table c with
  | none => simp [hl] at h
  | some r =>
    simp only [hl, Option.map_some, Option.some.injEq] at h
    exact (next_eq_of_lookup hb table hl).trans h

theorem reaches_orbit (c₀ : Configuration (Fin N)) (n : ℕ) :
    StateTransition.Reaches (optionStep hb table) c₀ (orbit hb table c₀ n) := by
  induction n with
  | zero => exact Relation.ReflTransGen.refl
  | succ n ih =>
    rw [orbit_succ]
    cases h : lookup hb table (orbit hb table c₀ n) with
    | none => rw [next_eq_of_none hb table h]; exact ih
    | some r =>
      apply ih.tail
      change optionStep hb table (orbit hb table c₀ n) = some _
      rw [optionStep, h, Option.map_some, next_eq_of_lookup hb table h]

theorem orbit_of_reaches {c₀ c : Configuration (Fin N)}
    (h : StateTransition.Reaches (optionStep hb table) c₀ c) :
    ∃ n, orbit hb table c₀ n = c := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | tail _ he ih =>
    obtain ⟨n, rfl⟩ := ih
    exact ⟨n + 1, next_eq_of_optionStep hb table he⟩

theorem eval_dom_iff_halts (c₀ : Configuration (Fin N)) :
    (StateTransition.eval (optionStep hb table) c₀).Dom ↔ History.Halts hb table c₀ := by
  rw [Part.dom_iff_mem]
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨hr, hs⟩ := StateTransition.mem_eval.mp hc
    obtain ⟨n, hn⟩ := orbit_of_reaches hb table hr
    exact ⟨n, hn ▸ (optionStep_none hb table c).mp hs⟩
  · rintro ⟨n, hn⟩
    exact ⟨_, StateTransition.mem_eval.mpr
      ⟨reaches_orbit hb table c₀ n, (optionStep_none hb table _).mpr hn⟩⟩

end VelocityDetection.Stacks
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_MachineHistory
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.MachineHistory
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
open Turing Stacks
variable {b N : ℕ} [NeZero b] [NeZero N]

theorem initial_active (M : TM0.Machine (Fin b) (Fin N)) (w : List (Fin b)) :
    (lookup (NeZero.pos b) (table M) (initial w)).isSome :=
  Prelude.lookup_initial (NeZero.pos b) (TapeCodes.table M) 0 0 (TapeCodes.word w)

theorem halts_iff (M : TM0.Machine (Fin b) (Fin N)) (w : List (Fin b)) :
    History.Halts (NeZero.pos b) (table M) (initial w) ↔ (TM0.eval M w).Dom := by
  rw [table, initial, Prelude.halts_initial]
  exact (Stacks.eval_dom_iff_halts (NeZero.pos b) (TapeCodes.table M)
    (TapeCodes.initial w)).symm.trans (TapeCodes.eval_dom_iff M w)

end VelocityDetection.MachineHistory
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_PeriodicMildMild
attribute [-simp] _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.curve_apply _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.lower_curve _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.restrict_jets _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.short_curve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.PeriodicSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_differentiate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_laplace _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_restrict _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.PeriodicMild
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open scoped Topology ContDiff ZeroAtInfty BigOperators
open PeriodicSpace.Jets WeakVolterra
variable {T S ν : ℝ} {a b : ℕ}

theorem evolution_mild (hT : 0 ≤ T) (hν : 0 < ν) (W : Fin 2 → TimeCurve T a)
    (g : TimeCurve T a) : Mild hT ν W g (evolution hT hν W g) := by
  intro t
  have hh := (existsUnique_mild hT hν W g).exists.choose_spec t
  simpa only [sourceCurve_apply, driftKernel_apply, integral_neg, sub_eq_add_neg,
    evolution] using hh

theorem mild_unique (hT : 0 ≤ T) (hν : 0 < ν) (W : Fin 2 → TimeCurve T a)
    (g : TimeCurve T a) {q r : TimeCurve T a}
    (hq : Mild hT ν W g q) (hr : Mild hT ν W g r) : q = r := by
  apply (existsUnique_mild hT hν W g).unique
  · intro t
    simpa only [sourceCurve_apply, driftKernel_apply, integral_neg, sub_eq_add_neg] using hq t
  · intro t
    simpa only [sourceCurve_apply, driftKernel_apply, integral_neg, sub_eq_add_neg] using hr t

theorem integrableOn_source (hT : 0 ≤ T) (g : TimeCurve T a) (ν t : ℝ) :
    IntegrableOn (fun s => heat ν s (extend hT g (t - s))) (Ioc (0 : ℝ) t) := by
  have hc : Continuous (fun s : ℝ => heat ν s (extend hT g (t - s))) :=
    by
      change Continuous ((fun p : ℝ × E a => heat ν p.1 p.2) ∘
        (fun s : ℝ => (s, extend hT g (t - s))))
      apply Continuous.comp
      · exact continuous_heat_joint (a := a) ν
      · exact continuous_id.prodMk ((continuous_extend hT g).comp (continuous_const.sub continuous_id))
  exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self

theorem integrableOn_drift (hT : 0 ≤ T) (hν : 0 < ν)
    (W : Fin 2 → TimeCurve T a) (q : TimeCurve T a) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntegrableOn (fun s => driftKernel hT (ν := ν) W s (t - s) (extend hT q (t - s)))
      (Ioc (0 : ℝ) t) :=
  integrable_causal hT (driftKernel hT (ν := ν) W) (driftBound (ν := ν) W)
    (continuousOn_driftKernel hT hν W) (integrableOn_driftBound hT W)
    (fun s _ => driftBound_nonneg W s) (fun _ hs r J => norm_driftKernel_le hT hν W hs.1 r J) q ht

@[simp] theorem restrict_sourceCurve (hT : 0 ≤ T) (hab : a ≤ b) (g : TimeCurve T b)
    (ν : ℝ) (t : Icc (0 : ℝ) T) :
    restrict hab (sourceCurve hT (ν := ν) g t) =
      sourceCurve hT (ν := ν) (lowerCurve hab g) t := by
  simp only [sourceCurve_apply, extend_lowerCurve]
  change restrictL hab (∫ s in Ioc (0 : ℝ) t.val, heat ν s (extend hT g (t.val - s))) = _
  rw [← (restrictL hab).integral_comp_comm (integrableOn_source hT g ν t.val)]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s _
  exact restrict_heat hab ν s _

@[simp] theorem restrict_driftKernel (hT : 0 ≤ T) (hab : a ≤ b)
    (W : Fin 2 → TimeCurve T b) (ν s r : ℝ) (J : E b) :
    restrict hab (driftKernel hT (ν := ν) W s r J) =
      driftKernel hT (ν := ν) (fun i => lowerCurve hab (W i)) s r (restrict hab J) := by
  simp only [driftKernel_apply]
  change restrictL hab (-∑ i : Fin 2, _) = _
  rw [map_neg, map_sum]
  simp only [restrictL_apply, restrict_heatGradient, restrict_product, extend_lowerCurve]

theorem lower_evolution (hT : 0 ≤ T) (hν : 0 < ν) (hab : a ≤ b)
    (W : Fin 2 → TimeCurve T b) (g : TimeCurve T b) :
    lowerCurve hab (evolution hT hν W g) =
      evolution hT hν (fun i => lowerCurve hab (W i)) (lowerCurve hab g) := by
  apply mild_unique hT hν _ _ ?_ (evolution_mild hT hν _ _)
  intro t
  let q := evolution hT hν W g
  have hh := congrArg (restrictL hab) (evolution_mild hT hν W g t)
  rw [map_add, ← (restrictL hab).integral_comp_comm (integrableOn_drift hT hν W q t.property)] at hh
  simpa only [restrictL_apply, restrict_sourceCurve, restrict_driftKernel,
    lowerCurve_apply, extend_lowerCurve] using hh

theorem extend_shortCurve (hS : 0 ≤ S) (hT : 0 ≤ T) (hST : S ≤ T)
    (q : TimeCurve T a) {r : ℝ} (hr : r ∈ Icc 0 S) :
    extend hS (shortCurve hST q) r = extend hT q r := by
  rw [extend_of_mem _ _ hr, extend_of_mem _ _ ⟨hr.1, hr.2.trans hST⟩]
  rfl

theorem short_driftKernel (hS : 0 ≤ S) (hT : 0 ≤ T) (hST : S ≤ T)
    (W : Fin 2 → TimeCurve T a) (q : TimeCurve T a) (ν s : ℝ) {r : ℝ}
    (hr : r ∈ Icc 0 S) :
    driftKernel hS (ν := ν) (fun i => shortCurve hST (W i)) s r
      (extend hS (shortCurve hST q) r) =
      driftKernel hT (ν := ν) W s r (extend hT q r) := by
  simp only [driftKernel_apply, extend_shortCurve hS hT hST _ hr]

theorem short_evolution (hS : 0 ≤ S) (hT : 0 ≤ T) (hST : S ≤ T) (hν : 0 < ν)
    (W : Fin 2 → TimeCurve T a) (g : TimeCurve T a) :
    shortCurve hST (evolution hT hν W g) =
      evolution hS hν (fun i => shortCurve hST (W i)) (shortCurve hST g) := by
  apply mild_unique hS hν _ _ ?_ (evolution_mild hS hν _ _)
  intro t
  let t' : Icc (0 : ℝ) T := ⟨t.val, t.property.1, t.property.2.trans hST⟩
  have hh := evolution_mild hT hν W g t'
  change evolution hT hν W g t' = _
  rw [hh, sourceCurve_apply, sourceCurve_apply]
  apply congrArg₂ (· + ·)
  · apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    change heat ν s (extend hT g (t.val - s)) = heat ν s (extend hS (shortCurve hST g) (t.val - s))
    rw [extend_shortCurve hS hT hST g (show t.val - s ∈ Icc 0 S by
      constructor <;> linarith [hs.1, hs.2, t.property.2])]
  · apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    have hr : t.val - s ∈ Icc 0 S := by
      constructor <;> linarith [hs.1, hs.2, t.property.2]
    exact (short_driftKernel hS hT hST W (evolution hT hν W g) ν s hr).symm

end VelocityDetection.PeriodicMild
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_PeriodicMildPeriodicData
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.PeriodicMild
open Set Function Filter MeasureTheory
open scoped Topology ContDiff ZeroAtInfty BigOperators
open PeriodicSpace.Jets WeakVolterra
variable {ν : ℝ} (hν : 0 < ν) (W : Fin 2 → PeriodicData) (g : PeriodicData)

@[simp] theorem lower_finiteSolution {T : ℝ} (hT : 0 ≤ T) {a b : ℕ} (hab : a ≤ b) :
    lowerCurve hab (finiteSolution hν W g hT b) = finiteSolution hν W g hT a := by
  simp only [finiteSolution, lower_evolution, PeriodicData.lower_curve]

@[simp] theorem short_finiteSolution {S T : ℝ} (hS : 0 ≤ S) (hT : 0 ≤ T)
    (hST : S ≤ T) (a : ℕ) :
    shortCurve hST (finiteSolution hν W g hT a) = finiteSolution hν W g hS a := by
  have hh := short_evolution hS hT hST hν (fun i => (W i).curve T a) (g.curve T a)
  simpa only [finiteSolution, PeriodicData.short_curve] using hh

theorem finiteSolution_agree {S T t : ℝ} (hS : 0 ≤ S) (hT : 0 ≤ T)
    (htS : t ∈ Icc 0 S) (htT : t ∈ Icc 0 T) (a : ℕ) :
    finiteSolution hν W g hS a ⟨t,htS⟩ = finiteSolution hν W g hT a ⟨t,htT⟩ := by
  rcases le_total S T with hST | hTS
  · have hh := congrArg (fun q : TimeCurve S a => q ⟨t,htS⟩)
      (short_finiteSolution hν W g hS hT hST a)
    exact hh.symm
  · have hh := congrArg (fun q : TimeCurve T a => q ⟨t,htT⟩)
      (short_finiteSolution hν W g hT hS hTS a)
    exact hh

theorem globalJets_eq_finite {T t : ℝ} (hT : 0 ≤ T) (ht : t ∈ Icc 0 T) (a : ℕ) :
    globalJets hν W g a t = finiteSolution hν W g hT a ⟨t,ht⟩ := by
  have hh := finiteSolution_agree hν W g
    (show 0 ≤ max t 0 + 1 by positivity) hT
    (show max t 0 ∈ Icc 0 (max t 0 + 1) from ⟨le_max_right _ _, by linarith⟩)
    (show max t 0 ∈ Icc 0 T by simpa only [max_eq_left ht.1] using ht) a
  simpa only [globalJets, max_eq_left ht.1] using hh

@[simp] theorem restrict_globalJets {a b : ℕ} (hab : a ≤ b) (t : ℝ) :
    restrict hab (globalJets hν W g b t) = globalJets hν W g a t := by
  exact congrArg (fun q => q ⟨max t 0, le_max_right _ _, by linarith⟩)
    (lower_finiteSolution hν W g (show 0 ≤ max t 0 + 1 by positivity) hab)

theorem continuousOn_globalJets (a : ℕ) : ContinuousOn (globalJets hν W g a) (Ici (0 : ℝ)) := by
  intro t ht
  change 0 ≤ t at ht
  let T := t + 1
  have hT : 0 ≤ T := by dsimp [T] <;> linarith [ht]
  have hn : Iio T ∈ 𝓝 t := Iio_mem_nhds (by dsimp [T] <;> linarith)
  have he : globalJets hν W g a =ᶠ[𝓝[Ici (0 : ℝ)] t]
      extend hT (finiteSolution hν W g hT a) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hn] with r hr hTr
    rw [globalJets_eq_finite hν W g hT ⟨hr, le_of_lt hTr⟩,
      extend_of_mem hT _ ⟨hr, le_of_lt hTr⟩]
  apply (continuous_extend hT (finiteSolution hν W g hT a)).continuousWithinAt.congr_of_eventuallyEq
    he ?_
  rw [globalJets_eq_finite hν W g hT ⟨ht, by dsimp [T] <;> linarith⟩,
    extend_of_mem hT _ ⟨ht, by dsimp [T] <;> linarith⟩]

theorem value_globalJets (a : ℕ) (t : ℝ) :
    value (globalJets hν W g a t) = scalar hν W g t := by
  have hh := congrArg value (restrict_globalJets hν W g (Nat.zero_le a) t)
  exact hh

theorem contDiff_scalar_space (t : ℝ) : ContDiff ℝ ∞ (scalar hν W g t) := by
  rw [contDiff_infty]
  intro a
  rw [← value_globalJets hν W g a t]
  exact contDiff_value _

end VelocityDetection.PeriodicMild
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_PeriodicTime
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.PeriodicSpace.Jets
open Set Function Filter MeasureTheory
open scoped Topology ContDiff ZeroAtInfty BigOperators

theorem hasDerivAt_of_evaluations {a : ℕ} {F G : ℝ → compatibleJets 2 a}
    (hG : Continuous G)
    (hd : ∀ t X, HasDerivAt (fun s => value (F s) X) (value (G t) X) t) (t : ℝ) :
    HasDerivAt F (G t) t := by
  have he (s : ℝ) : F s = F 0 + ∫ r in (0:ℝ)..s, G r := by
    apply value_injective
    funext X
    change value (F s) X = evaluate X (F 0 + ∫ r in (0:ℝ)..s, G r)
    rw [map_add]
    have hh := (evaluate (a := a) X).intervalIntegral_comp_comm (μ := volume)
      (hG.intervalIntegrable 0 s)
    rw [← hh]
    simp only [evaluate_apply]
    have hc : Continuous (fun r : ℝ => value (G r) X) := (evaluate X).continuous.comp hG
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r X)
      (hc.intervalIntegrable 0 s)]
    ring
  let : SecondCountableTopologyEither ℝ (compatibleJets 2 a) :=
    secondCountableTopologyEither_of_left _ _
  have hh := (intervalIntegral.integral_hasDerivAt_right (E := compatibleJets 2 a)
    (hG.intervalIntegrable 0 t) hG.stronglyMeasurable.stronglyMeasurableAtFilter
    hG.continuousAt).const_add (F 0)
  exact hh.congr_of_eventuallyEq (Eventually.of_forall he)

end VelocityDetection.PeriodicSpace.Jets
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_PeriodicMildTimeDerivative
attribute [-simp] _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.SmoothBump.packet_center
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.PeriodicMild.PeriodicData
open Set Function Filter MeasureTheory
open scoped Topology ContDiff ZeroAtInfty BigOperators
open PeriodicSpace.Jets

theorem hasDerivAt_scalar (d : PeriodicData) (t : ℝ) (X : Coord 2) :
    HasDerivAt (fun s => d.scalar s X) (d.timeDerivative.scalar t X) t := by
  have hh := (d.smooth.differentiable (by simp) (t,X)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t X))
  simpa only [comp_def, id_eq, uncurry_apply_pair, timeDerivative, JointCalculus.dAlong] using hh

theorem hasDerivAt_jets (d : PeriodicData) (a : ℕ) (t : ℝ) :
    HasDerivAt (d.jets a) (d.timeDerivative.jets a t) t := by
  apply hasDerivAt_of_evaluations (d.timeDerivative.continuous_jets a)
  intro r X
  simpa only [jets_value] using d.hasDerivAt_scalar r X

theorem contDiff_jets_nat (k : ℕ) (d : PeriodicData) (a : ℕ) :
    ContDiff ℝ k (d.jets a) := by
  induction k generalizing d with
  | zero => exact contDiff_zero.mpr (d.continuous_jets a)
  | succ k ih =>
    apply contDiff_succ_iff_hasFDerivAt.mpr
    refine ⟨fun t => (1 : ℝ →L[ℝ] ℝ).smulRight (d.timeDerivative.jets a t), ?_, ?_⟩
    · exact (ContinuousLinearMap.smulRightL ℝ ℝ (E a) 1).contDiff.comp (ih d.timeDerivative)
    · intro t
      exact (d.hasDerivAt_jets a t).hasFDerivAt

end VelocityDetection.PeriodicMild.PeriodicData
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_PeriodicSpaceContinuousProduct
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.PeriodicSpace.Jets
open Set Function Filter MeasureTheory
open scoped Topology ContDiff ZeroAtInfty BigOperators

theorem continuous_product {n a : ℕ} :
    Continuous (fun p : compatibleJets n a × compatibleJets n a => product p.1 p.2) := by
  have hc : Continuous (fun p : compatibleJets n a × compatibleJets n a => productL n a p.1) :=
    (productL n a).continuous.comp continuous_fst
  exact hc.clm_apply continuous_snd

end VelocityDetection.PeriodicSpace.Jets
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_PeriodicMildGlobalJetsClamp
attribute [-simp] _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.SmoothBump.packet_center
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.PeriodicMild
open Set Function Filter MeasureTheory
open scoped Topology ContDiff ZeroAtInfty BigOperators
open PeriodicSpace.Jets WeakVolterra
variable {ν : ℝ} (hν : 0 < ν) (W : Fin 2 → PeriodicData) (g : PeriodicData)

@[simp] theorem globalJets_clamp (a : ℕ) (t : ℝ) :
    globalJets hν W g a (max t 0) = globalJets hν W g a t := by
  exact globalJets_eq_finite hν W g
    (show 0 ≤ max t 0 + 1 by positivity)
    (show max t 0 ∈ Icc 0 (max t 0 + 1) from ⟨le_max_right _ _, by linarith⟩) a

theorem continuous_globalJets (a : ℕ) : Continuous (globalJets hν W g a) := by
  have hh := (continuousOn_globalJets hν W g a).comp_continuous
    (continuous_id.max continuous_const) (fun t : ℝ => le_max_right t 0)
  simp only [Function.comp_def, globalJets_clamp, id_eq] at hh
  convert hh using 1
  all_goals try with_reducible_and_instances rfl

theorem continuous_pdeSource (a : ℕ) : Continuous (pdeSource hν W g a) := by
  have hm (i : Fin 2) : Continuous (fun t : ℝ =>
      product ((W i).jets (a+1) t) (globalJets hν W g (a+1) t)) :=
    continuous_product.comp
      (((W i).continuous_jets (a+1)).prodMk (continuous_globalJets hν W g (a+1)))
  have hd (i : Fin 2) : Continuous (fun t : ℝ =>
      differentiate i (product ((W i).jets (a+1) t) (globalJets hν W g (a+1) t))) :=
    (differentiateL (n := 2) (a := a) i).continuous.comp (hm i)
  exact (g.continuous_jets a).sub (continuous_finsetSum _ (fun i _ => hd i))

@[simp] theorem restrict_pdeSource {a b : ℕ} (hab : a ≤ b) (t : ℝ) :
    restrict hab (pdeSource hν W g b t) = pdeSource hν W g a t := by
  change restrictL hab (g.jets b t - ∑ i : Fin 2,
    differentiate i (product ((W i).jets (b+1) t) (globalJets hν W g (b+1) t))) = _
  rw [map_sub, map_sum]
  simp only [restrictL_apply, PeriodicData.restrict_jets, restrict_differentiate,
    restrict_product, restrict_globalJets, pdeSource]

private theorem drift_global {T : ℝ} (hT : 0 ≤ T) {r s : ℝ}
    (hr : r ∈ Icc 0 T) (hs : 0 < s) (a : ℕ) :
    driftKernel hT (ν := ν) (fun i => (W i).curve T a) s r
      (extend hT (finiteSolution hν W g hT a) r) =
      -∑ i : Fin 2, heat ν s (differentiate i
        (product ((W i).jets (a+1) r) (globalJets hν W g (a+1) r))) := by
  simp only [driftKernel_apply, extend_of_mem hT _ hr, PeriodicData.curve_apply]
  rw [← globalJets_eq_finite hν W g hT hr a]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hh := heatGradient_restrict hν hs i
    (product ((W i).jets (a+1) r) (globalJets hν W g (a+1) r))
  simpa only [restrict_product, PeriodicData.restrict_jets, restrict_globalJets] using hh

theorem globalJets_mild (a : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    globalJets hν W g a t =
      (∫ s in Ioc (0:ℝ) t, heat ν s (extend ht (g.curve t a) (t-s))) +
        ∫ s in Ioc (0:ℝ) t,
          driftKernel ht (ν := ν) (fun i => (W i).curve t a) s (t-s)
            (extend ht (finiteSolution hν W g ht a) (t-s)) := by
  have he := evolution_mild ht hν (fun i => (W i).curve t a) (g.curve t a)
    (show Icc (0:ℝ) t from ⟨t,ht,le_rfl⟩)
  change finiteSolution hν W g ht a ⟨t,ht,le_rfl⟩ = _ at he
  rw [← globalJets_eq_finite hν W g ht ⟨ht,le_rfl⟩ a] at he
  rw [sourceCurve_apply] at he
  change globalJets hν W g a t =
    (∫ s in Ioc (0:ℝ) t, heat ν s (extend ht (g.curve t a) (t-s))) +
      ∫ s in Ioc (0:ℝ) t,
        driftKernel ht (ν := ν) (fun i => (W i).curve t a) s (t-s)
          (extend ht (finiteSolution hν W g ht a) (t-s)) at he
  exact he

private theorem heat_sub_sum (a : ℕ) (ν s : ℝ) (v : E a) (z : Fin 2 → E a) :
    heat ν s (v - ∑ i, z i) = heat ν s v + -(∑ i, heat ν s (z i)) := by
  have h := (heat (a := a) ν s).map_sub v (∑ i, z i)
  have hh := map_sum (heat (a := a) ν s) z Finset.univ
  rw [hh] at h
  exact h.trans (sub_eq_add_neg _ _)

private theorem combined_integrands (a : ℕ) {t s : ℝ} (ht : 0 ≤ t)
    (hs : s ∈ Ioc (0:ℝ) t) :
    heat ν s (extend ht (g.curve t a) (t-s)) +
      driftKernel ht (ν := ν) (fun i => (W i).curve t a) s (t-s)
        (extend ht (finiteSolution hν W g ht a) (t-s)) =
      heat ν s (pdeSource hν W g a (t-s)) := by
  have hr : t-s ∈ Icc 0 t := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  rw [extend_of_mem ht (g.curve t a) hr, PeriodicData.curve_apply,
    drift_global hν W g ht hr hs.1 a]
  exact (heat_sub_sum a ν s (g.jets a (t-s)) (fun i =>
    differentiate i (product ((W i).jets (a+1) (t-s))
      (globalJets hν W g (a+1) (t-s))))).symm

theorem globalJets_integral (a : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    globalJets hν W g a t =
      ∫ s in Ioc (0:ℝ) t, heat ν s (pdeSource hν W g a (t-s)) := by
  have he := globalJets_mild hν W g a ht
  have hiS := integrableOn_source ht (g.curve t a) ν t
  have hiD := integrableOn_drift ht hν (fun i => (W i).curve t a)
    (finiteSolution hν W g ht a) (show t ∈ Icc 0 t from ⟨ht,le_rfl⟩)
  rw [← integral_add hiS hiD] at he
  refine he.trans ?_
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s hs
  exact combined_integrands hν W g a ht hs

end VelocityDetection.PeriodicMild
end

noncomputable section
namespace VelocityDetection.PeriodicMild
open Set Function Filter MeasureTheory
open scoped Topology ContDiff ZeroAtInfty BigOperators
open PeriodicSpace.Jets WeakVolterra
variable {ν : ℝ} (hν : 0 < ν) (W : Fin 2 → PeriodicData) (g : PeriodicData)

theorem globalJets_integral_time (a : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    globalJets hν W g a t =
      ∫ r in (0:ℝ)..t, heat ν (t-r) (pdeSource hν W g a r) := by
  rw [globalJets_integral hν W g a ht]
  rw [← intervalIntegral.integral_of_le ht]
  have hh := intervalIntegral.integral_comp_sub_left
    (f := fun r : ℝ => heat ν (t-r) (pdeSource hν W g a r)) (a := 0) (b := t) t
  simpa only [sub_sub_cancel, sub_self, sub_zero] using hh

@[simp] theorem globalJets_zero (a : ℕ) : globalJets hν W g a 0 = 0 := by
  rw [globalJets_integral_time hν W g a (le_refl 0), intervalIntegral.integral_same]

@[simp] theorem globalJets_nonpos (a : ℕ) {t : ℝ} (ht : t ≤ 0) :
    globalJets hν W g a t = 0 := by
  rw [← globalJets_clamp hν W g a t, max_eq_right ht, globalJets_zero]

theorem globalJets_duhamel (a : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    globalJets hν W g a t = duhamel ν (pdeSource hν W g (a+2)) t := by
  rw [globalJets_integral_time hν W g a ht]
  simp only [duhamel, restrict_pdeSource]

theorem hasDerivWithinAt_globalJets (a : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (globalJets hν W g a) (timeGenerator hν W g a t) (Ici (0:ℝ)) t := by
  have hh := hasDerivWithinAt_duhamel hν (continuous_pdeSource hν W g (a+2)) ht
  have he : ((∫ r in (0:ℝ)..t, ν • heat ν (t-r) (laplaceJet (pdeSource hν W g (a+2) r))) +
      restrict (by omega : a ≤ a+2) (pdeSource hν W g (a+2) t)) =
      timeGenerator hν W g a t := by
    rw [restrict_pdeSource, intervalIntegral.integral_smul,
      ← laplace_integral_heat (continuous_pdeSource hν W g (a+2)) ν t,
      ← globalJets_integral_time hν W g (a+2) ht]
    rfl
  rw [he] at hh
  exact hh.congr_of_mem (fun r hr => globalJets_duhamel hν W g a hr) ht

end VelocityDetection.PeriodicMild
end

noncomputable section
namespace VelocityDetection.PeriodicMild
open Set Function Filter MeasureTheory
open scoped Topology ContDiff ZeroAtInfty BigOperators
open PeriodicSpace.Jets WeakVolterra
variable {ν : ℝ} (hν : 0 < ν) (W : Fin 2 → PeriodicData) (g : PeriodicData)
variable (hg : ∀ t : ℝ, t ≤ 0 → ∀ X, g.scalar t X = 0)
include hg

theorem sourceJets_nonpos (a : ℕ) {t : ℝ} (ht : t ≤ 0) : g.jets a t = 0 := by
  apply value_injective
  funext X
  rw [PeriodicData.jets_value]
  exact hg t ht X

@[simp] theorem timeGenerator_nonpos (a : ℕ) {t : ℝ} (ht : t ≤ 0) :
    timeGenerator hν W g a t = 0 := by
  have hm (i : Fin 2) :
      product ((W i).jets (a+1) t) (globalJets hν W g (a+1) t) = 0 := by
    rw [globalJets_nonpos hν W g (a+1) ht]
    exact (productL 2 (a+1) ((W i).jets (a+1) t)).map_zero
  simp only [timeGenerator, pdeSource, sourceJets_nonpos g hg a ht,
    globalJets_nonpos hν W g (a+2) ht, ← laplaceL_apply, map_zero,
    hm, ← differentiateL_apply, map_zero, smul_zero, Finset.sum_const_zero,
    sub_zero, zero_add]

theorem hasDerivAt_globalJets (a : ℕ) (t : ℝ) :
    HasDerivAt (globalJets hν W g a) (timeGenerator hν W g a t) t := by
  by_cases ht : 0 < t
  · exact (hasDerivWithinAt_globalJets hν W g a ht.le).hasDerivAt (Ici_mem_nhds ht)
  · have ht' : t ≤ 0 := le_of_not_gt ht
    rw [timeGenerator_nonpos hν W g hg a ht']
    by_cases hlt : t < 0
    · apply (hasDerivAt_const t (0 : E a)).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds hlt] with r hr
      exact globalJets_nonpos hν W g a (le_of_lt hr)
    · have he : t = 0 := le_antisymm ht' (le_of_not_gt hlt)
      subst t
      have hl : HasDerivWithinAt (globalJets hν W g a) 0 (Iic (0:ℝ)) 0 := by
        apply (hasDerivWithinAt_const (0:ℝ) (Iic 0) (0 : E a)).congr_of_mem
        · intro r hr
          exact globalJets_nonpos hν W g a hr
        · exact (show (0:ℝ) ∈ Iic (0:ℝ) from le_refl (0:ℝ))
      have hr := hasDerivWithinAt_globalJets hν W g a (le_refl 0)
      rw [timeGenerator_nonpos hν W g hg a (le_refl 0)] at hr
      simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hl.union hr

theorem contDiff_globalJets_nat (k : ℕ) (a : ℕ) :
    ContDiff ℝ k (globalJets hν W g a) := by
  induction k generalizing a with
  | zero => exact contDiff_zero.mpr (continuous_globalJets hν W g a)
  | succ k ih =>
    have hp : ContDiff ℝ k (pdeSource hν W g a) := by
      have hm (i : Fin 2) : ContDiff ℝ k (fun t : ℝ =>
          product ((W i).jets (a+1) t) (globalJets hν W g (a+1) t)) :=
        ((productL 2 (a+1)).contDiff.comp
          ((W i).contDiff_jets_nat k (a+1))).clm_apply (ih (a+1))
      have hd (i : Fin 2) : ContDiff ℝ k (fun t : ℝ =>
          differentiate i (product ((W i).jets (a+1) t) (globalJets hν W g (a+1) t))) :=
        (differentiateL (n := 2) (a := a) i).contDiff.comp (hm i)
      exact (g.contDiff_jets_nat k a).sub (ContDiff.sum (fun i _ => hd i))
    have hg' : ContDiff ℝ k (timeGenerator hν W g a) :=
      (((laplaceL 2 a).contDiff.comp (ih (a+2))).const_smul ν).add hp
    apply contDiff_succ_iff_hasFDerivAt.mpr
    refine ⟨fun t => (1 : ℝ →L[ℝ] ℝ).smulRight (timeGenerator hν W g a t), ?_, ?_⟩
    · exact (ContinuousLinearMap.smulRightL ℝ ℝ (E a) 1).contDiff.comp hg'
    · intro t
      exact (hasDerivAt_globalJets hν W g hg a t).hasFDerivAt

end VelocityDetection.PeriodicMild
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_PeriodicMildContDiffScalar
attribute [-simp] _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.SmoothBump.packet_center
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.PeriodicMild
open Set Function Filter MeasureTheory
open scoped Topology ContDiff ZeroAtInfty BigOperators
open PeriodicSpace.Jets WeakVolterra SpatialCalculus
variable {ν : ℝ} (hν : 0 < ν) (W : Fin 2 → PeriodicData) (g : PeriodicData)

theorem contDiff_scalar (hg : ∀ t : ℝ, t ≤ 0 → ∀ X, g.scalar t X = 0) :
    ContDiff ℝ ∞ (uncurry (scalar hν W g)) := by
  apply contDiff_infty.mpr
  intro a
  have hh := contDiff_uncurry_value a (contDiff_globalJets_nat hν W g hg a a)
  simp only [value_globalJets] at hh
  convert hh using 1
  all_goals try with_reducible_and_instances rfl
  rfl

theorem value_timeGenerator (a : ℕ) (t : ℝ) (X : Coord 2) :
    value (timeGenerator hν W g a t) X =
      ν * laplacian (scalar hν W g) t X + g.scalar t X -
        ∑ i : Fin 2, partialD i (fun Y => (W i).scalar t Y * scalar hν W g t Y) X := by
  change evaluate X (ν • laplaceJet (globalJets hν W g (a+2) t) +
    (g.jets a t - ∑ i : Fin 2, differentiate i
      (product ((W i).jets (a+1) t) (globalJets hν W g (a+1) t)))) = _
  rw [map_add, map_smul, map_sub, map_sum]
  simp only [evaluate_apply, value_laplaceJet, value_globalJets,
    PeriodicData.jets_value, value_differentiate, value_product]
  change ν * (∑ i : Fin 2, partialD i (partialD i (scalar hν W g t)) X) +
    (g.scalar t X - ∑ i : Fin 2, partialD i
      (fun Y => (W i).scalar t Y * scalar hν W g t Y) X) = _
  change ν * laplacian (scalar hν W g) t X + (g.scalar t X - _) = _
  ring

theorem timeD_scalar {t : ℝ} (ht : 0 ≤ t) (X : Coord 2) :
    timeD (scalar hν W g) t X = value (timeGenerator hν W g 0 t) X := by
  have hh : HasFDerivAt (evaluate X : E 0 →L[ℝ] ℝ) (evaluate X)
      (globalJets hν W g 0 t) :=
    ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := E 0) (F := ℝ) (evaluate X)
  have hd := HasFDerivAt.comp_hasDerivWithinAt (𝕜 := ℝ) (F := E 0) (E := ℝ)
    (l := evaluate X) (l' := evaluate X) t hh
    (hasDerivWithinAt_globalJets hν W g 0 ht)
  exact hd.derivWithin (uniqueDiffOn_Ici (0:ℝ) t ht)

theorem scalar_conservation {t : ℝ} (ht : 0 ≤ t) (X : Coord 2) :
    timeD (scalar hν W g) t X +
      ∑ i : Fin 2, partialD i (fun Y => (W i).scalar t Y * scalar hν W g t Y) X =
        ν * laplacian (scalar hν W g) t X + g.scalar t X := by
  rw [timeD_scalar hν W g ht, value_timeGenerator]
  ring

theorem scalar_equation
    (hdiv : ∀ t : ℝ, 0 ≤ t → ∀ X, divergence (fun t X i => (W i).scalar t X) t X = 0)
    {t : ℝ} (ht : 0 ≤ t) (X : Coord 2) :
    timeD (scalar hν W g) t X +
      advection (fun t X i => (W i).scalar t X) (scalar hν W g) t X =
        ν * laplacian (scalar hν W g) t X + g.scalar t X := by
  have hw (i : Fin 2) : ContDiff ℝ ∞ ((W i).scalar t) :=
    (W i).smooth.comp (contDiff_const.prodMk contDiff_id)
  have hp (i : Fin 2) := partialD_mul i (f := (W i).scalar t) (g := scalar hν W g t)
    ((hw i).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))
    ((contDiff_scalar_space hν W g t).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) X
  have he : (∑ i : Fin 2, partialD i
      (fun Y => (W i).scalar t Y * scalar hν W g t Y) X) =
      advection (fun t X i => (W i).scalar t X) (scalar hν W g) t X := by
    simp only [hp, Finset.sum_add_distrib, ← Finset.sum_mul]
    change divergence (fun t X i => (W i).scalar t X) t X * scalar hν W g t X +
      advection (fun t X i => (W i).scalar t X) (scalar hν W g) t X = _
    rw [hdiv t ht X, zero_mul, zero_add]
  exact he ▸ scalar_conservation hν W g ht X

@[simp] theorem scalar_zero (X : Coord 2) : scalar hν W g 0 X = 0 := by
  simp only [scalar, globalJets_zero]
  rfl

theorem periodic_scalar (t : ℝ) : FactorsThrough (scalar hν W g t) PeriodicSpace.cover := by
  intro X Y hXY
  exact congrArg (fun Z => (entry (globalJets hν W g 0 t) 0 (le_refl 0) Fin.elim0) Z) hXY

end VelocityDetection.PeriodicMild
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_TimeBlocks
attribute [-simp] _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicMild.scalar_zero _root_.OAI.VelocityDetection.PeriodicMild.timeGenerator_nonpos _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothBump.packet_center _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_restrict
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.TimeBlocks
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators
variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (F : Family (n := n) (E := E))

theorem at_rest {t : ℝ} (ht : t ≤ 1) : total F t = 0 := by
  rw [eq_finite F (L := 0) (by simpa using ht)]
  funext X
  change (∑ k ∈ Finset.range 0, F.term k t X) = 0
  simp only [Finset.range_zero,Finset.sum_empty]

theorem eq_term (k : ℕ) {t : ℝ} (ht : t ∈ Icc ((k:ℝ)+1) ((k:ℝ)+2)) :
    total F t = F.term k t := by
  funext X
  apply tsum_eq_single k
  intro j hj
  rcases lt_or_gt_of_ne hj with h | h
  · have hh : (j:ℝ)+1 ≤ k := by exact_mod_cast h
    exact congrFun (F.after j t (by linarith [ht.1])) X
  · have hh : (k:ℝ)+1 ≤ j := by exact_mod_cast h
    exact congrFun (F.before j t (by linarith [ht.2])) X

end VelocityDetection.TimeBlocks
end

noncomputable section
namespace VelocityDetection.TimeBlocks
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators
open SpatialCalculus

theorem slice_derivative_congr {n : ℕ} {f g : ScalarField n} {t : ℝ} (h : f t = g t)
    (i : Fin n) : spatialD i f t = spatialD i g t := by
  funext X
  change partialD i (f t) X = partialD i (g t) X
  rw [h]

theorem slice_advection_congr {n : ℕ} (a : VectorField n) {f g : ScalarField n} {t : ℝ}
    (h : f t = g t) : advection a f t = advection a g t := by
  funext X
  simp only [advection,slice_derivative_congr h]

theorem advection_zero {n : ℕ} (a : VectorField n) {f : ScalarField n} {t : ℝ}
    (h : f t = 0) : advection a f t = 0 := by
  rw [slice_advection_congr a (g := fun _ _ => 0) h]
  funext X
  simp only [advection,spatialD,deriv_const,mul_zero,Finset.sum_const_zero,Pi.zero_apply]

theorem spatialD_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → ScalarField n)
    (hf : ∀ k ∈ s, ∀ t, Differentiable ℝ (f k t)) (i : Fin n) :
    spatialD i (fun t X => ∑ k ∈ s, f k t X) = fun t X => ∑ k ∈ s, spatialD i (f k) t X := by
  funext t X
  exact partialD_sum s (fun k => f k t) (fun k hk => hf k hk t) i X

theorem laplacian_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → ScalarField n)
    (hf : ∀ k ∈ s, ContDiff ℝ ∞ (uncurry (f k))) :
    laplacian (fun t X => ∑ k ∈ s, f k t X) = fun t X => ∑ k ∈ s, laplacian (f k) t X := by
  have hs : ∀ k ∈ s, ∀ t, Differentiable ℝ (f k t) :=
    fun k hk t => ((hf k hk).comp (contDiff_const.prodMk contDiff_id)).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  have hd (i : Fin n) : ∀ k ∈ s, ∀ t, Differentiable ℝ ((spatialD i (f k)) t) :=
    fun k hk t => ((TailSpace.Jets.contDiff_uncurry_spatialD (hf k hk) i).comp
      (contDiff_const.prodMk contDiff_id)).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  funext t X
  simp only [laplacian,spatialD_sum s f hs]
  simp only [spatialD_sum s (fun k => spatialD _ (f k)) (hd _)]
  exact Finset.sum_comm

theorem advection_sum {n : ℕ} {ι : Type*} (a : VectorField n) (s : Finset ι) (f : ι → ScalarField n)
    (hf : ∀ k ∈ s, ∀ t, Differentiable ℝ (f k t)) :
    advection a (fun t X => ∑ k ∈ s, f k t X) = fun t X => ∑ k ∈ s, advection a (f k) t X := by
  funext t X
  simp only [advection,spatialD_sum s f hf,Finset.mul_sum]
  exact Finset.sum_comm

end VelocityDetection.TimeBlocks
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_BurstTotal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.BurstTotal
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators
open ChartRouting BurstSchedule Periodization SpatialCalculus
variable (A : RoutingData) (ν : ℝ)

theorem field_rest (hν : 0 ≤ ν) {t : ℝ} (ht : t ≤ 1) : field A ν t = 0 :=
  TimeBlocks.at_rest (fieldFamily A ν hν) ht

theorem source_rest (hν : 0 ≤ ν) (q : ℕ) {t : ℝ} (ht : t ≤ 1) : source A ν q t = 0 :=
  TimeBlocks.at_rest (sourceFamily A ν hν q) ht

theorem field_divergence (hν : 0 ≤ ν) (t : ℝ) (X : Coord 2) : divergence (field A ν) t X = 0 := by
  obtain ⟨L,hL⟩ := exists_nat_gt t
  have he := TimeBlocks.eq_finite (fieldFamily A ν hν) (L := L) (by linarith : t ≤ (L:ℝ)+1)
  have hr : divergence (field A ν) t X =
      divergence (fun r Y => ∑ k ∈ Finset.range L, BurstBlock.field A ν k r Y) t X := by
    unfold divergence spatialD
    apply Finset.sum_congr rfl
    intro i _
    congr 2
    funext s
    exact congrFun (congrFun he (update X i s)) i
  rw [hr,divergence_sum]
  · exact Finset.sum_eq_zero (fun k _ => BurstBlock.divergence_field A ν k t X)
  · intro k _ s
    exact contDiff_slice (BurstBlock.contDiff_field A ν k) s

theorem field_at_block (hν : 0 ≤ ν) (k : ℕ) {t : ℝ}
    (ht : t ∈ Icc ((k:ℝ)+1) ((k:ℝ)+2)) : field A ν t = BurstBlock.field A ν k t :=
  TimeBlocks.eq_term (fieldFamily A ν hν) k ht

theorem contDiff_scalar (hν : 0 < ν) (q : ℕ) : ContDiff ℝ ∞ (uncurry (scalar A ν hν q)) := by
  apply PeriodicMild.contDiff_scalar
  intro t ht X
  exact congrFun (source_rest A ν hν.le q (by linarith)) X

theorem scalar_periodic (hν : 0 < ν) (q : ℕ) (t : ℝ) :
    FactorsThrough (scalar A ν hν q t) PeriodicSpace.cover :=
  PeriodicMild.periodic_scalar hν (driftData A ν hν.le) (sourceData A ν hν.le q) t

theorem scalar_initial (hν : 0 < ν) (q : ℕ) (X : Coord 2) : scalar A ν hν q 0 X = 0 :=
  PeriodicMild.scalar_zero hν (driftData A ν hν.le) (sourceData A ν hν.le q) X

theorem scalar_equation (hν : 0 < ν) (q : ℕ) {t : ℝ} (ht : 0 ≤ t) (X : Coord 2) :
    timeD (scalar A ν hν q) t X + advection (field A ν) (scalar A ν hν q) t X =
      ν*laplacian (scalar A ν hν q) t X+source A ν q t X :=
  PeriodicMild.scalar_equation hν (driftData A ν hν.le) (sourceData A ν hν.le q)
    (fun t _ X => field_divergence A ν hν.le t X) ht X

theorem scalar_residual (hν : 0 < ν) (q : ℕ) {t : ℝ} (ht : 0 ≤ t) (X : Coord 2) :
    PeriodicComparison.residual ν (field A ν) (scalar A ν hν q) t X = source A ν q t X := by
  unfold PeriodicComparison.residual
  rw [← JointCalculus.timeD_eq_deriv ht X ((contDiff_scalar A ν hν q).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) (t,X)),
    scalar_equation A ν hν q ht X]
  ring

end VelocityDetection.BurstTotal
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_BurstTotalReferenceSum
attribute [-simp] _root_.OAI.VelocityDetection.Effective.ChartRecipe.cast_scale _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_clock _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_duration _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_localTime _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_weight _root_.OAI.VelocityDetection.MachineTorus.trace_initial
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.BurstTotal
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators
open ChartRouting BurstSchedule Periodization SpatialCalculus
variable (A : RoutingData) (ν : ℝ) (tr : RoutingArray.Trace A)

theorem reference_rest (hν : 0 ≤ ν) (k : ℕ) {t : ℝ} (ht : t ≤ 1) :
    BurstBlock.reference A ν tr k t = 0 :=
  BurstBlock.reference_zero A ν tr k
    (Or.inl (localTime_before A ν hν k (ht.trans (by linarith [Nat.cast_nonneg (α := ℝ) k]))))

theorem reference_transport (hν : 0 ≤ ν) (k : ℕ)
    (h : ∀ n < k+1, tr.stopped n = false) (t : ℝ) (X : Coord 2) :
    deriv (fun s => BurstBlock.reference A ν tr k s X) t +
      advection (field A ν) (BurstBlock.reference A ν tr k) t X =
        BurstBlock.source A ν (tr.address 0) k t X := by
  have ha : advection (field A ν) (BurstBlock.reference A ν tr k) t X =
      advection (BurstBlock.field A ν k) (BurstBlock.reference A ν tr k) t X := by
    by_cases ht : t ∈ Icc ((k:ℝ)+1) ((k:ℝ)+2)
    · simp only [advection,congrFun (field_at_block A ν hν k ht) X]
    · have hz : BurstBlock.reference A ν tr k t = 0 := by
        apply BurstBlock.reference_zero A ν tr k
        rcases lt_or_ge t ((k:ℝ)+1) with hlt | hge
        · exact Or.inl (localTime_before A ν hν k hlt.le)
        · exact Or.inr (localTime_after A ν hν k (le_of_lt (lt_of_not_ge (fun hle => ht ⟨hge,hle⟩))))
      rw [congrFun (TimeBlocks.advection_zero (field A ν) hz) X,
        congrFun (TimeBlocks.advection_zero (BurstBlock.field A ν k) hz) X]
  rw [ha]
  exact BurstBlock.reference_transport A ν tr k h t X

@[fun_prop] theorem contDiff_referenceSum (L : ℕ)
    (h : ∀ n < L, tr.stopped n = false) :
    ContDiff ℝ ∞ (uncurry (referenceSum A ν tr L)) :=
  ContDiff.sum (fun k hk => BurstBlock.contDiff_reference A ν tr k
    (fun n hn => h n (lt_of_lt_of_le hn (Finset.mem_range.mp hk))))

theorem referenceSum_periodic (L : ℕ) (t : ℝ) :
    FactorsThrough (referenceSum A ν tr L t) PeriodicSpace.cover := by
  intro X Y hXY
  exact Finset.sum_congr rfl (fun k _ => BurstBlock.reference_periodic A ν tr k t hXY)

theorem referenceSum_transport (hν : 0 ≤ ν) (L : ℕ)
    (h : ∀ n < L, tr.stopped n = false) {t : ℝ} (ht : t ≤ (L:ℝ)+1) (X : Coord 2) :
    deriv (fun s => referenceSum A ν tr L s X) t +
      advection (field A ν) (referenceSum A ν tr L) t X = source A ν (tr.address 0) t X := by
  have hsm (k : ℕ) (hk : k ∈ Finset.range L) := BurstBlock.contDiff_reference A ν tr k
    (fun n hn => h n (lt_of_lt_of_le hn (Finset.mem_range.mp hk)))
  change deriv (fun s => ∑ k ∈ Finset.range L, BurstBlock.reference A ν tr k s X) t +
    advection (field A ν) (fun s Y => ∑ k ∈ Finset.range L, BurstBlock.reference A ν tr k s Y) t X = _
  have hd (k : ℕ) (hk : k ∈ Finset.range L) :
      DifferentiableAt ℝ (fun s => BurstBlock.reference A ν tr k s X) t :=
    ((hsm k hk).comp (contDiff_id.prodMk contDiff_const)).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) t
  rw [deriv_fun_sum hd,
    TimeBlocks.advection_sum (field A ν) (Finset.range L) (BurstBlock.reference A ν tr)
      (fun k hk s => ((hsm k hk).comp (contDiff_const.prodMk contDiff_id)).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)),
    ← Finset.sum_add_distrib]
  have he : source A ν (tr.address 0) t X =
      ∑ k ∈ Finset.range L, BurstBlock.source A ν (tr.address 0) k t X :=
    congrFun (TimeBlocks.eq_finite (sourceFamily A ν hν (tr.address 0)) ht) X
  rw [he]
  exact Finset.sum_congr rfl (fun k hk => reference_transport A ν tr hν k
    (fun n hn => h n (lt_of_lt_of_le hn (Finset.mem_range.mp hk))) t X)

@[fun_prop] theorem contDiff_barrierSum (L : ℕ) : ContDiff ℝ 2 (barrierSum A ν L) :=
  ContDiff.sum (fun k _ => contDiff_barrier A ν k)

theorem deriv_barrierSum (L : ℕ) (t : ℝ) : deriv (barrierSum A ν L) t =
    ∑ k ∈ Finset.range L, deriv (barrier A ν k) t :=
  deriv_fun_sum (fun k _ => (contDiff_barrier A ν k).differentiable (by norm_num) t)

theorem barrierSum_bounds (L : ℕ) (t : ℝ) : barrierSum A ν L t ∈ Icc (0:ℝ) (1/8) :=
  ⟨Finset.sum_nonneg (fun k _ => (barrier_bounds A ν k t).1),
    (Finset.sum_le_sum (fun k _ => (barrier_bounds A ν k t).2)).trans (error_sum_le L)⟩

theorem referenceSum_laplacian (hν : 0 ≤ ν) (L : ℕ)
    (h : ∀ n < L, tr.stopped n = false) (t : ℝ) (X : Coord 2) :
    ν*|laplacian (referenceSum A ν tr L) t X| ≤ deriv (barrierSum A ν L) t := by
  change ν*|laplacian (fun s Y => ∑ k ∈ Finset.range L, BurstBlock.reference A ν tr k s Y) t X| ≤ _
  rw [TimeBlocks.laplacian_sum (Finset.range L) (BurstBlock.reference A ν tr)
    (fun k hk => BurstBlock.contDiff_reference A ν tr k
      (fun n hn => h n (lt_of_lt_of_le hn (Finset.mem_range.mp hk)))),deriv_barrierSum]
  apply (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hν).trans
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun k hk => BurstBlock.reference_laplacian_barrier A ν tr hν k
    (fun n hn => h n (lt_of_lt_of_le hn (Finset.mem_range.mp hk))) t X)

theorem scalar_prefix_error (hν : 0 < ν) (L : ℕ)
    (h : ∀ n < L, tr.stopped n = false) {t : ℝ} (ht : t ∈ Icc (0:ℝ) ((L:ℝ)+1))
    (X : Coord 2) : |scalar A ν hν (tr.address 0) t X-referenceSum A ν tr L t X| ≤ 1/8 := by
  have hzero : referenceSum A ν tr L 0 X = 0 := by
    exact Finset.sum_eq_zero (fun k _ => congrFun (reference_rest A ν tr hν.le k (by norm_num)) X)
  have hh := PeriodicComparison.diffusion_error (g := source A ν (tr.address 0))
    hν.le (by positivity : (0:ℝ) ≤ (L:ℝ)+1)
    ((contDiff_scalar A ν hν (tr.address 0)).of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)))
    ((contDiff_referenceSum A ν tr L h).of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)))
    (scalar_periodic A ν hν (tr.address 0)) (referenceSum_periodic A ν tr L)
    (contDiff_barrierSum A ν L)
    (fun _ hs Y => scalar_residual A ν hν (tr.address 0) hs.1 Y)
    (fun _ hs Y => referenceSum_transport A ν tr hν.le L h hs.2 Y)
    (fun s _ Y => referenceSum_laplacian A ν tr hν.le L h s Y)
    (fun Y => by
      rw [scalar_initial,show referenceSum A ν tr L 0 Y = 0 from
        Finset.sum_eq_zero (fun k _ => congrFun (reference_rest A ν tr hν.le k (by norm_num)) Y),
        sub_self,abs_zero]
      exact (barrierSum_bounds A ν L 0).1)
  exact (hh t ht X).trans (barrierSum_bounds A ν L t).2

theorem strip_representative (X : Coord 2) (hY : X 1 ∈ Icc (0:ℝ) 1) :
    ∃ Y : Coord 2, (∀ i, Y i ∈ Icc (0:ℝ) 1) ∧ Y 1 = X 1 ∧
      PeriodicSpace.cover X = PeriodicSpace.cover Y := by
  let Y : Coord 2 := ![Int.fract (X 0),X 1]
  refine ⟨Y,?_,rfl,?_⟩
  · intro i
    fin_cases i
    · exact ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
    · exact hY
  · apply cover_eq_iff.mpr
    refine ⟨![Int.floor (X 0),0],?_⟩
    ext i
    fin_cases i
    · change X 0 = Int.fract (X 0)+(Int.floor (X 0):ℝ)
      exact (sub_add_cancel _ _).symm
    · change X 1 = X 1+(0:ℤ)
      simp

theorem nonterminal_small (hν : 0 < ν) (hnever : ¬ tr.Stops)
    {t : ℝ} (ht : 0 ≤ t) (X : Coord 2) (hY : X 1 ∈ Ioo (1/32:ℝ) (1/8)) :
    scalar A ν hν (tr.address 0) t X ≤ 1/8 := by
  have hactive (n : ℕ) : tr.stopped n = false := by
    cases h : tr.stopped n
    · rfl
    · exact False.elim (hnever ⟨n,h⟩)
  obtain ⟨Y,hYcube,hYY,hXY⟩ := strip_representative X ⟨by linarith [hY.1],by linarith [hY.2]⟩
  rw [scalar_periodic A ν hν (tr.address 0) t hXY]
  obtain ⟨L,hL⟩ := exists_nat_gt t
  have he := scalar_prefix_error A ν tr hν L (fun n _ => hactive n) ⟨ht,by linarith⟩ Y
  have hz : referenceSum A ν tr L t Y = 0 := by
    exact Finset.sum_eq_zero (fun k _ => BurstBlock.reference_zero_detector A ν tr k
      (fun n _ => hactive n) t hYcube (by rw [hYY]; exact hY.2))
  rw [hz,sub_zero] at he
  exact (le_abs_self _).trans he

theorem terminal_large (hν : 0 < ν) (hinit : tr.stopped 0 = false)
    (hreach : tr.Stops) :
    ∃ t : ℝ, 0 ≤ t ∧ ∃ X : Coord 2, X 1 ∈ Ioo (1/32:ℝ) (1/8) ∧
      (3/4:ℝ) < scalar A ν hν (tr.address 0) t X := by
  let hex : ∃ n, tr.stopped n = true := hreach
  have hzero : Nat.find hex ≠ 0 := by
    intro hz
    have h := Nat.find_spec hex
    rw [hz,hinit] at h
    cases h
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hzero
  have hfirst : tr.stopped (k+1) = true := by simpa only [hk] using Nat.find_spec hex
  have hactive (n : ℕ) (hn : n < k+1) : tr.stopped n = false :=
    Bool.eq_false_iff.mpr (Nat.find_min hex (by omega))
  let t : ℝ := (k:ℝ)+1+duration A ν k/2
  have hdur := duration_pos A ν hν.le k
  have hdurs := duration_small A ν hν.le k
  have ht : 0 ≤ t := by dsimp [t] <;> positivity
  have htt : t ∈ Icc ((k:ℝ)+1) ((k:ℝ)+2) := by dsimp [t]; constructor <;> linarith
  have hlocal : localTime A ν k t = 1/2 := by
    unfold localTime
    dsimp [t]
    field_simp
    ring
  have hclock : clock A ν k t = k+1 := by
    change phase (k+1) (localTime A ν k t) = _
    rw [hlocal,phase_middle (k+1) (by norm_num : (1/2:ℝ) ∈ Icc (1/4:ℝ) (5/8))]
    push_cast
    rfl
  have hweight : weight A ν k t = 1 := by
    change amplitude (localTime A ν k t) = _
    rw [hlocal]
    exact amplitude_middle (by norm_num)
  let X := BurstBlock.center A ν tr k t
  have hX : X 1 = 1/16 := by
    change ChartTrace.route A tr (k+1) (clock A ν k t) 1 = _
    rw [hclock,ChartTrace.route_after A tr (k+1) (by simp)]
    simp [ChartTrace.vertex,ChartTrace.height,hfirst,origin]
    norm_num
  refine ⟨t,ht,X,by rw [hX]; norm_num,?_⟩
  have he := scalar_prefix_error A ν tr hν (k+1) hactive
    (t := t) ⟨ht,by push_cast <;> linarith [htt.2]⟩ X
  have href : referenceSum A ν tr (k+1) t X = 1 := by
    change (∑ j ∈ Finset.range (k+1), BurstBlock.reference A ν tr j t X) = _
    rw [Finset.sum_eq_single k]
    · exact (BurstBlock.reference_center A ν tr k hactive t).trans hweight
    · intro j hj hjk
      have hh : (j:ℝ)+2 ≤ t := by
        have hle : (j:ℝ)+1 ≤ k := by exact_mod_cast (show j < k by have := Finset.mem_range.mp hj; omega)
        linarith [htt.1]
      exact congrFun (BurstBlock.reference_zero A ν tr j
        (Or.inr (localTime_after A ν hν.le j hh))) X
    · exact fun h => (h (Finset.mem_range.mpr (Nat.lt_succ_self _))).elim
  rw [href] at he
  linarith [(abs_le.mp he).1]

theorem detection (hν : 0 < ν) (hinit : tr.stopped 0 = false) :
    Observation.torusEvent (velocity A ν hν (tr.address 0)) ↔ tr.Stops := by
  constructor
  · rintro ⟨t,ht,x,hy₀,hy₁,hbig⟩
    by_contra hn
    have hsmall := nonterminal_small A ν tr hν hn ht (horizontal x) ⟨hy₀,hy₁⟩
    change (1/2:ℝ) < scalar A ν hν (tr.address 0) t (horizontal x) at hbig
    linarith
  · intro h
    obtain ⟨t,ht,X,hX,hbig⟩ := terminal_large A ν tr hν hinit h
    refine ⟨t,ht,Observation.join X 0,hX.1,hX.2,?_⟩
    change (1/2:ℝ) < scalar A ν hν (tr.address 0) t (horizontal (Observation.join X 0))
    rw [Observation.horizontal_join]
    linarith

end VelocityDetection.BurstTotal
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_PeriodicCalculus
attribute [-simp] _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.curve_apply _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.restrict_jets _root_.OAI.VelocityDetection.PeriodicMild.driftKernel_apply _root_.OAI.VelocityDetection.PeriodicMild.extend_lowerCurve _root_.OAI.VelocityDetection.PeriodicMild.globalJets_clamp _root_.OAI.VelocityDetection.PeriodicMild.globalJets_nonpos _root_.OAI.VelocityDetection.PeriodicMild.globalJets_zero _root_.OAI.VelocityDetection.PeriodicMild.lowerCurve_apply _root_.OAI.VelocityDetection.PeriodicMild.restrict_driftKernel _root_.OAI.VelocityDetection.PeriodicMild.restrict_globalJets _root_.OAI.VelocityDetection.PeriodicMild.restrict_pdeSource _root_.OAI.VelocityDetection.PeriodicMild.restrict_sourceCurve _root_.OAI.VelocityDetection.PeriodicMild.scalar_zero _root_.OAI.VelocityDetection.PeriodicMild.shortCurve_apply _root_.OAI.VelocityDetection.PeriodicMild.timeGenerator_nonpos _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothBump.packet_center _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_restrict
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.PeriodicCalculus
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators
open PeriodicSpace Periodization JointCalculus
variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem periodic_jet {f : ℝ → Coord n → E}
    (hp : ∀ t, FactorsThrough (f t) cover) (d : ℕ) (t : ℝ) :
    FactorsThrough (fun X => iteratedFDeriv ℝ d (uncurry f) (t,X)) cover := by
  intro X Y hXY
  have hz : cover (Y-X) = 0 := by rw [cover_sub,hXY,sub_self]
  have he : (fun q : ℝ × Coord n => uncurry f (q+(0,Y-X))) = uncurry f := by
    funext q
    change f (q.1+0) (q.2+(Y-X)) = f q.1 q.2
    rw [add_zero]
    apply hp q.1
    rw [cover_add,hz,add_zero]
  have hh := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := uncurry f) d (0,Y-X) (t,X)
  rw [he] at hh
  have hpt : (t,X)+(0,Y-X) = (t,Y) := by ext <;> simp
  rw [hpt] at hh
  exact hh

theorem periodic_dAlong {f : ℝ → Coord n → E}
    (hp : ∀ t, FactorsThrough (f t) cover) (v : ℝ × Coord n) (t : ℝ) :
    FactorsThrough (fun X => dAlong v (uncurry f) (t,X)) cover := by
  intro X Y hXY
  have hz : cover (Y-X) = 0 := by rw [cover_sub,hXY,sub_self]
  have he : (fun q : ℝ × Coord n => uncurry f (q+(0,Y-X))) = uncurry f := by
    funext q
    change f (q.1+0) (q.2+(Y-X)) = f q.1 q.2
    rw [add_zero]
    apply hp q.1
    rw [cover_add,hz,add_zero]
  have hh := fderiv_comp_add_right (𝕜 := ℝ) (f := uncurry f) (x := (t,X)) (0,Y-X)
  rw [he] at hh
  have hpt : (t,X)+(0,Y-X) = (t,Y) := by ext <;> simp
  rw [hpt] at hh
  exact congrArg (fun A => A v) hh

theorem periodic_residual {a : VectorField 2}
    (hp : ∀ t, FactorsThrough (a t) cover) (ν t : ℝ) :
    FactorsThrough (fun X => residual ν (uncurry a) (t,X)) cover := by
  have hc (i : Fin 2) : ∀ t, FactorsThrough (fun X => a t X i) cover :=
    fun t _ _ h => congrFun (hp t h) i
  have hd (i : Fin 2) (v : ℝ × Coord 2) := periodic_dAlong (hc i) v
  have hdd (i : Fin 2) (v w : ℝ × Coord 2) := periodic_dAlong (hd i w) v
  intro X Y hXY
  ext i
  have d1 (i : Fin 2) (v : ℝ × Coord 2) :
      dAlong v (fun p : ℝ × Coord 2 => a p.1 p.2 i) (t,X) =
        dAlong v (fun p : ℝ × Coord 2 => a p.1 p.2 i) (t,Y) := hd i v t hXY
  have d2 (i : Fin 2) (v w : ℝ × Coord 2) :
      dAlong v (dAlong w (fun p : ℝ × Coord 2 => a p.1 p.2 i)) (t,X) =
        dAlong v (dAlong w (fun p : ℝ × Coord 2 => a p.1 p.2 i)) (t,Y) := hdd i v w t hXY
  simp only [JointCalculus.residual,uncurry,d1,d2,hp t hXY]

theorem finite_cylinder_bounds {f : ℝ → Coord n → E}
    (hf : ContDiff ℝ ∞ (uncurry f)) (hp : ∀ t, FactorsThrough (f t) cover)
    (T : ℝ) (d : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ t ∈ Icc (0:ℝ) T, ∀ X, ‖iteratedFDeriv ℝ d (uncurry f) (t,X)‖ ≤ C := by
  have hh : Continuous (fun q => ‖iteratedFDeriv ℝ d (uncurry f) q‖) :=
    (hf.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
  obtain ⟨C,hC⟩ := ((isCompact_Icc : IsCompact (Icc (0:ℝ) T)).prod (isCompact_Icc : IsCompact (Icc (0 : Coord n) 1))).bddAbove_image hh.continuousOn
  refine ⟨max 0 C,le_max_left _ _,?_⟩
  intro t ht X
  let Y : Coord n := fun i => Int.fract (X i)
  have hY : Y ∈ Icc (0 : Coord n) 1 :=
    ⟨fun i => Int.fract_nonneg (X i),fun i => (Int.fract_lt_one (X i)).le⟩
  have hXY : cover X = cover Y := by
    apply cover_eq_iff.mpr
    refine ⟨fun i => ⌊X i⌋,?_⟩
    ext i
    exact (sub_add_cancel _ _).symm
  have he := periodic_jet hp d t hXY
  change iteratedFDeriv ℝ d (uncurry f) (t,X) = iteratedFDeriv ℝ d (uncurry f) (t,Y) at he
  rw [he]
  exact (hC ⟨(t,Y),⟨ht,hY⟩,rfl⟩).trans (le_max_right _ _)

omit [NormedSpace ℝ E] in
theorem support_extend {K : Set (Coord n)} {f : ℝ → Coord n → E}
    (hs : ∀ t X, f t X ≠ 0 → X ∈ K) (t : ℝ) (X : Coord n)
    (hX : cover X ∉ cover '' K) : extend f t X = 0 := by
  change (∑' k : Fin n → ℤ, f t (X-lattice k)) = 0
  apply (tsum_congr _).trans (tsum_zero)
  intro k
  by_contra h
  have hcover : cover (X-lattice k) = cover X := by
    apply cover_eq_iff.mpr
    refine ⟨-k,?_⟩
    ext i
    simp [lattice,sub_eq_add_neg]
  exact hX ⟨X-lattice k,hs t _ h,hcover⟩

theorem support_residual {K : Set (Torus 2)} (hK : IsClosed K) {a : VectorField 2}
    (hs : ∀ t X, cover X ∉ K → a t X = 0)
    (ν t : ℝ) (X : Coord 2) (hX : cover X ∉ K) :
    residual ν (uncurry a) (t,X) = 0 := by
  have hv : ∀ᶠ q : ℝ × Coord 2 in 𝓝 (t,X), cover q.2 ∉ K :=
    (hK.isOpen_compl.preimage ((continuous_cover 2).comp continuous_snd)).mem_nhds hX
  have he : uncurry a =ᶠ[𝓝 (t,X)] 0 := hv.mono (fun q hq => hs q.1 q.2 hq)
  rw [(eventuallyEq_residual ν he).eq_of_nhds]
  ext i
  simp only [JointCalculus.residual, Pi.zero_apply, zero_mul, add_zero]
  have hd (v : ℝ × Coord 2) : dAlong v (fun _ : ℝ × Coord 2 => (0:ℝ)) = 0 := by
    ext q; simp [dAlong]
  have hd0 (v : ℝ × Coord 2) : dAlong v (0 : ℝ × Coord 2 → ℝ) = 0 := hd v
  simp only [hd,hd0,Pi.zero_apply,add_zero,mul_zero,sub_zero]

theorem periodic_lift {a : VectorField 2} {g : ScalarField 2}
    (ha : ∀ t, FactorsThrough (a t) cover) (hg : ∀ t, FactorsThrough (g t) cover)
    (t : ℝ) : FactorsThrough (liftVelocity a g t) cover := by
  intro X Y hXY
  have hh : cover (horizontal X) = cover (horizontal Y) := by
    ext i
    fin_cases i
    · exact congrFun hXY 0
    · exact congrFun hXY 1
  simp only [liftVelocity,ha t hh,hg t hh]

end VelocityDetection.PeriodicCalculus
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_BurstTotalForce
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.BurstTotal
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators
open ChartRouting BurstSchedule Periodization SpatialCalculus JointCalculus PeriodicCalculus
variable (A : RoutingData) (ν : ℝ)

theorem force_periodic (hν : 0 ≤ ν) (q : ℕ) (t : ℝ) :
    FactorsThrough (force A ν q t) PeriodicSpace.cover :=
  by
    convert periodic_lift (periodic_residual (field_periodic A ν hν) ν)
      (source_periodic A ν hν q) t using 1
    all_goals try with_reducible_and_instances rfl
    funext X
    simp only [BurstTotal.force, JointCalculus.lift, JointCalculus.projection_apply,
      liftVelocity, uncurry]

theorem force_finite_derivative_bounds (hν : 0 ≤ ν) (q : ℕ) (T : ℝ) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0:ℝ) T, ∀ X,
      ‖iteratedFDeriv ℝ d (uncurry (force A ν q)) (t,X)‖ ≤ C :=
  finite_cylinder_bounds (contDiff_force A ν hν q) (force_periodic A ν hν q) T d

theorem field_support (t : ℝ) (X : Coord 2)
    (hX : PeriodicSpace.cover X ∉ PeriodicSpace.cover '' chartSet) : field A ν t X = 0 := by
  unfold field
  apply (tsum_congr _).trans (tsum_zero)
  intro k
  change deriv (clock A ν k) t • periodicPrefix A (k+1) (clock A ν k t) X = 0
  rw [show periodicPrefix A (k+1) (clock A ν k t) X = 0 from
    support_extend (prefix_support A (k+1)) (clock A ν k t) X hX,smul_zero]

theorem source_support (q : ℕ) (c : A.Instruction 0) (hc : A.source 0 c = q)
    (t : ℝ) (X : Coord 2) (hX : PeriodicSpace.cover X ∉ PeriodicSpace.cover '' chartSet) :
    source A ν q t X = 0 := by
  unfold source
  apply (tsum_congr _).trans (tsum_zero)
  intro k
  exact support_extend (BurstBlock.rawSource_support A ν q k c hc) t X hX

theorem force_support (q : ℕ) (c : A.Instruction 0) (hc : A.source 0 c = q)
    (t : ℝ) (X : Coord 3)
    (hX : PeriodicSpace.cover (horizontal X) ∉ PeriodicSpace.cover '' chartSet) :
    force A ν q t X = 0 := by
  have hK := compact_chartSet.image (PeriodicSpace.continuous_cover 2)
  have hr := support_residual hK.isClosed (field_support A ν) ν t (horizontal X) hX
  have hs := source_support A ν q c hc t (horizontal X) hX
  simp only [force,lift,projection_apply,hr,hs,Pi.zero_apply,uncurry_apply_pair]
  ext i
  fin_cases i <;> rfl

theorem force_eq_triangular (hν : 0 ≤ ν) (q : ℕ) {t : ℝ} (ht : 0 ≤ t) (X : Coord 3) :
    force A ν q t X = triangularForce ν (field A ν) (source A ν q) t X := by
  simp only [force,lift,projection_apply,
    residual_eq_horizontalResidual ν (a := field A ν) (contDiff_field A ν hν) ht,
    triangularForce,liftVelocity,uncurry_apply_pair]

@[fun_prop] theorem contDiff_velocity (hν : 0 < ν) (q : ℕ) :
    ContDiff ℝ ∞ (uncurry (velocity A ν hν q)) :=
  by
    convert JointCalculus.contDiff_lift (contDiff_field A ν hν.le)
      (contDiff_scalar A ν hν q) using 1
    all_goals try with_reducible_and_instances rfl
    funext p
    simp only [uncurry, BurstTotal.velocity, liftVelocity, JointCalculus.lift,
      JointCalculus.projection_apply]

theorem velocity_periodic (hν : 0 < ν) (q : ℕ) (t : ℝ) :
    FactorsThrough (velocity A ν hν q t) PeriodicSpace.cover :=
  periodic_lift (field_periodic A ν hν.le) (scalar_periodic A ν hν q) t

theorem navierStokes (hν : 0 < ν) (q : ℕ) :
    NavierStokes ν (velocity A ν hν q) (fun _ _ => 0) (force A ν q) := by
  have hn := triangular_reduction ν (field A ν) (scalar A ν hν q) (source A ν q)
    (fun t _ => field_divergence A ν hν.le t) (fun _ ht => scalar_equation A ν hν q ht)
    (fun X => congrFun (field_rest A ν hν.le (t := 0) (by norm_num)) X) (scalar_initial A ν hν q)
  refine ⟨?_,hn.2⟩
  intro t ht X i
  rw [force_eq_triangular A ν hν.le q ht]
  exact hn.1 t ht X i

end VelocityDetection.BurstTotal
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_TorusClass
attribute [-simp] _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.curve_apply _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.restrict_jets _root_.OAI.VelocityDetection.PeriodicMild.driftKernel_apply _root_.OAI.VelocityDetection.PeriodicMild.extend_lowerCurve _root_.OAI.VelocityDetection.PeriodicMild.globalJets_clamp _root_.OAI.VelocityDetection.PeriodicMild.globalJets_nonpos _root_.OAI.VelocityDetection.PeriodicMild.globalJets_zero _root_.OAI.VelocityDetection.PeriodicMild.lowerCurve_apply _root_.OAI.VelocityDetection.PeriodicMild.restrict_driftKernel _root_.OAI.VelocityDetection.PeriodicMild.restrict_globalJets _root_.OAI.VelocityDetection.PeriodicMild.restrict_pdeSource _root_.OAI.VelocityDetection.PeriodicMild.restrict_sourceCurve _root_.OAI.VelocityDetection.PeriodicMild.scalar_zero _root_.OAI.VelocityDetection.PeriodicMild.shortCurve_apply _root_.OAI.VelocityDetection.PeriodicMild.timeGenerator_nonpos _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothBump.packet_center _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_restrict
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.TorusClass
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators

theorem D_mul {f g : Space → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (i : Fin 3) (x : Space) :
    D i (fun y => f y * g y) x = D i f x * g x + f x * D i g x := by
  simp only [D, fderiv_fun_mul (hf x) (hg x), add_apply,
    smul_apply, smul_eq_mul]
  ring

theorem D_sub {f g : Space → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (i : Fin 3) (x : Space) :
    D i (fun y => f y - g y) x = D i f x - D i g x := by
  simp only [D, fderiv_fun_sub (hf x) (hg x), sub_apply]

theorem continuous_D {f : Space → ℝ} (hf : ContDiff ℝ 1 f) (i : Fin 3) :
    Continuous (D i f) := (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const

theorem contDiff_D {f : Space → ℝ} (hf : ContDiff ℝ 2 f) (i : Fin 3) :
    ContDiff ℝ 1 (D i f) := (hf.fderiv_right (by norm_num)).clm_apply contDiff_const

theorem integrable_continuous {f : Space → ℝ} (hf : Continuous f) :
    Integrable f measure := hf.continuousOn.integrableOn_Icc

theorem memLp_continuous {f : Space → ℝ} (hf : Continuous f) (p : ENNReal) :
    MemLp f p measure := by
  obtain ⟨C,hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : Space) 1)).exists_bound_of_continuousOn
    hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C ((ae_restrict_mem measurableSet_Icc).mono hC)

theorem periodic_faces {f : Space → ℝ} (hp : periodic f) (i : Fin 3) (x : Coord 2) :
    f (i.insertNth 1 x) = f (i.insertNth 0 x) := by
  apply hp
  apply Periodization.cover_eq_iff.mpr
  refine ⟨Pi.single i 1,?_⟩
  ext j
  rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k,rfl⟩
  · simp [Periodization.lattice]
  · simp [Periodization.lattice, Fin.succAbove_ne]

theorem integral_D_eq_zero {f : Space → ℝ} (hf : ContDiff ℝ 1 f)
    (hp : periodic f) (i : Fin 3) : (∫ x, D i f x ∂measure) = 0 := by
  let F : Fin 3 → Space → ℝ := fun j x => if j = i then f x else 0
  have hF (j : Fin 3) : ContDiff ℝ 1 (F j) := by
    by_cases hj : j = i
    · simpa [F,hj] using hf
    · simp [F,hj,contDiff_const]
  have hD (x : Space) : (∑ j : Fin 3, fderiv ℝ (F j) x (Pi.single j 1)) = D i f x := by
    have he (j : Fin 3) : fderiv ℝ (F j) x (Pi.single j 1) = if j = i then D i f x else 0 := by
      by_cases hj : j = i
      · subst j; simp [F,D,frame]
      · simp [F,hj]
    simp only [he,Finset.sum_ite_eq',Finset.mem_univ,ite_true, if_true]
  have hh := integral_divergence_of_hasFDerivAt_off_countable' (0 : Space) 1
    (by intro j; norm_num) F (fun j => fderiv ℝ (F j)) ∅ countable_empty
    (fun j => (hF j).continuous.continuousOn)
    (fun x _ j => ((hF j).differentiable (by norm_num) x).hasFDerivAt)
    (by simpa only [hD,measure,IntegrableOn] using integrable_continuous (continuous_D hf i))
  simp only [hD] at hh
  change (∫ x in Icc (0 : Space) 1, D i f x) = 0
  rw [hh]
  apply Finset.sum_eq_zero
  intro j _
  have he : (fun x : Coord 2 => F j (j.insertNth 1 x)) =
      (fun x : Coord 2 => F j (j.insertNth 0 x)) := by
    funext x
    by_cases hj : j = i
    · simp only [F,hj,ite_true, if_true]
      exact periodic_faces hp i x
    · simp [F,hj]
  change (∫ x in Icc ((0 : Space) ∘ j.succAbove) ((1 : Space) ∘ j.succAbove),
    F j (j.insertNth 1 x)) - (∫ x in Icc ((0 : Space) ∘ j.succAbove) ((1 : Space) ∘ j.succAbove),
    F j (j.insertNth 0 x)) = 0
  rw [he,sub_self]

theorem periodic_D {f : Space → ℝ} (_hf : Differentiable ℝ f)
    (hp : periodic f) (i : Fin 3) : periodic (D i f) := by
  intro X Y hXY
  have hz : PeriodicSpace.cover (Y-X) = 0 := by rw [PeriodicSpace.cover_sub,hXY,sub_self]
  have he : (fun q : Space => f (q+(Y-X))) = f := by
    funext q
    apply hp
    rw [PeriodicSpace.cover_add,hz,add_zero]
  have hh := fderiv_comp_add_right (𝕜 := ℝ) (f := f) (x := X) (Y-X)
  rw [he,show X+(Y-X) = Y from by abel] at hh
  exact congrArg (fun L : Space →L[ℝ] ℝ => L (frame i)) hh

theorem periodic_sub {f g : Space → ℝ} (hf : periodic f) (hg : periodic g) :
    periodic (fun x => f x - g x) := fun _ _ h => by dsimp only; rw [hf h,hg h]

theorem periodic_mul {f g : Space → ℝ} (hf : periodic f) (hg : periodic g) :
    periodic (fun x => f x * g x) := fun _ _ h => by dsimp only; rw [hf h,hg h]

theorem integral_mul_D {f g : Space → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hfp : periodic f) (hgp : periodic g) (i : Fin 3)
    (_hfg : Integrable (fun x => f x * g x) measure)
    (hdfg : Integrable (fun x => D i f x * g x) measure)
    (hfdg : Integrable (fun x => f x * D i g x) measure) :
    (∫ x, f x * D i g x ∂measure) = -(∫ x, D i f x * g x ∂measure) := by
  have hh := integral_D_eq_zero (hf.mul hg) (periodic_mul hfp hgp) i
  simp only [D_mul (hf.differentiable (by norm_num)) (hg.differentiable (by norm_num)),
    integral_add hdfg hfdg] at hh
  linarith only [hh]

theorem integrable_mul_L2 {f g : Space → ℝ}
    (hf : MemLp f 2 measure) (hg : MemLp g 2 measure) :
    Integrable (fun x => f x * g x) measure := hf.integrable_mul hg

theorem integrable_sq_L2 {f : Space → ℝ} (hf : MemLp f 2 measure) :
    Integrable (fun x => (f x)^2) measure := by
  simpa only [sq] using integrable_mul_L2 hf hf

theorem integrable_bdd_mul {a f : Space → ℝ} {B : ℝ}
    (ha : Continuous a) (hb : ∀ x, |a x| ≤ B) (hf : Integrable f measure) :
    Integrable (fun x => a x * f x) measure :=
  hf.bdd_mul ha.aestronglyMeasurable (ae_of_all _ fun x => by simpa using hb x)

theorem integral_transport_energy {e : Space → ℝ} {v : Space → Vect} {B : ℝ}
    (he : ContDiff ℝ 1 e) (hv : ∀ i, ContDiff ℝ 1 (fun x => v x i))
    (hep : periodic e) (hvp : ∀ i, periodic (fun x => v x i))
    (he2 : MemLp e 2 measure) (hDe2 : ∀ i, MemLp (D i e) 2 measure)
    (hvb : ∀ x i, |v x i| ≤ B) (hDvb : ∀ x i, |D i (fun y => v y i) x| ≤ B)
    (hvdiv : ∀ x, div v x = 0) :
    (∫ x, ∑ i, v x i * e x * D i e x ∂measure) = 0 := by
  have hdi (i : Fin 3) : Integrable (fun x => D i (fun y => v y i) x * (e x)^2) measure :=
    integrable_bdd_mul (continuous_D (hv i) i) (fun x => hDvb x i) (integrable_sq_L2 he2)
  have hti (i : Fin 3) : Integrable (fun x => v x i * e x * D i e x) measure := by
    simpa only [mul_assoc] using integrable_bdd_mul (hv i).continuous (fun x => hvb x i)
      (integrable_mul_L2 he2 (hDe2 i))
  have hid (i : Fin 3) :
      2 * (∫ x, v x i * e x * D i e x ∂measure) =
        -(∫ x, D i (fun y => v y i) x * (e x)^2 ∂measure) := by
    have hdsq (x : Space) : D i (fun y => (e y)^2) x = 2 * e x * D i e x := by
      simp only [sq, D_mul (he.differentiable (by norm_num)) (he.differentiable (by norm_num))]
      ring
    have hsqper : periodic (fun x => (e x)^2) := fun X Y h => by dsimp only; rw [hep h]
    have hh := integral_mul_D (hv i) (he.pow 2) (hvp i) hsqper i
      (integrable_bdd_mul (hv i).continuous (fun x => hvb x i) (integrable_sq_L2 he2)) (hdi i)
      (by
        simp_rw [hdsq]
        convert (hti i).const_mul 2 using 1; ext x; ring)
    simpa only [hdsq, show (fun x => v x i * (2 * e x * D i e x)) =
      (fun x => 2 * (v x i * e x * D i e x)) by funext x; ring,
      integral_const_mul] using hh
  have hi : Integrable (fun x => ∑ i, v x i * e x * D i e x) measure :=
    integrable_finsetSum _ (fun i _ => hti i)
  have hh : 2 * (∫ x, ∑ i, v x i * e x * D i e x ∂measure) = 0 := by
    rw [integral_finsetSum _ (fun i _ => hti i), Finset.mul_sum]
    simp_rw [hid]
    rw [Finset.sum_neg_distrib, ← integral_finsetSum _ (fun i _ => hdi i)]
    have hzero : (fun x => ∑ i, D i (fun y => v y i) x * (e x)^2) = (fun _ => 0) := by
      funext x
      rw [← Finset.sum_mul]
      change div v x * (e x)^2 = 0
      rw [hvdiv, zero_mul]
    rw [hzero, integral_zero, neg_zero]
  linarith

theorem integral_pressure_work {e : Space → Vect} {q : Space → ℝ}
    (he : ∀ i, ContDiff ℝ 1 (fun x => e x i)) (hq : ContDiff ℝ 1 q)
    (hep : ∀ i, periodic (fun x => e x i)) (hqp : periodic q)
    (he2 : ∀ i, MemLp (fun x => e x i) 2 measure)
    (hDe2 : ∀ i, MemLp (D i (fun x => e x i)) 2 measure)
    (hq2 : MemLp q 2 measure) (hDq2 : ∀ i, MemLp (D i q) 2 measure)
    (hediv : ∀ x, div e x = 0) :
    (∫ x, ∑ i, e x i * D i q x ∂measure) = 0 := by
  have h1 (i : Fin 3) := integrable_mul_L2 (he2 i) (hDq2 i)
  have h2 (i : Fin 3) := integrable_mul_L2 (hDe2 i) hq2
  rw [integral_finsetSum _ (fun i _ => h1 i)]
  simp_rw [integral_mul_D (he _) hq (hep _) hqp _
    (integrable_mul_L2 (he2 _) hq2) (h2 _) (h1 _)]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ (fun i _ => h2 i)]
  have hz : (fun x => ∑ i, D i (fun y => e y i) x * q x) = (fun _ => 0) := by
    funext x
    rw [← Finset.sum_mul]
    change div e x * q x = 0
    rw [hediv, zero_mul]
  rw [hz, integral_zero, neg_zero]

theorem integral_laplacian_energy {e : Space → ℝ}
    (he : ContDiff ℝ 2 e) (hep : periodic e) (he2 : MemLp e 2 measure)
    (hDe2 : ∀ i, MemLp (D i e) 2 measure)
    (hDDe2 : ∀ i, MemLp (D i (D i e)) 2 measure) :
    (∫ x, e x * lap e x ∂measure) = -(∫ x, ∑ i, (D i e x)^2 ∂measure) := by
  have hi (i : Fin 3) := integrable_mul_L2 he2 (hDDe2 i)
  have hi' (i : Fin 3) := integrable_sq_L2 (hDe2 i)
  simp only [lap, Finset.mul_sum, integral_finsetSum _ (fun i _ => hi i)]
  have he1 : ContDiff ℝ 1 e := he.of_le (by norm_num)
  have hid (i : Fin 3) :
      (∫ x, e x * D i (D i e) x ∂measure) = -(∫ x, (D i e x)^2 ∂measure) := by
    simpa only [sq] using integral_mul_D he1 (contDiff_D he i) hep
      (periodic_D (he1.differentiable (by norm_num)) hep i) i
      (integrable_mul_L2 he2 (hDe2 i)) (integrable_mul_L2 (hDe2 i) (hDe2 i)) (hi i)
  simp_rw [hid]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ (fun i _ => hi' i)]

theorem stretching_bound (e : Vect) (A : Fin 3 → Fin 3 → ℝ) {B : ℝ}
    (_hB : 0 ≤ B) (hA : ∀ i k, |A i k| ≤ B) :
    -(∑ i, ∑ k, e i * e k * A i k) ≤ 3 * B * (∑ i, (e i)^2) := by
  have hb (i k : Fin 3) : -(e i * e k * A i k) ≤ (B / 2) * ((e i)^2 + (e k)^2) := by
    have hy : |e i * e k| ≤ ((e i)^2 + (e k)^2) / 2 := by
      apply abs_le.mpr
      constructor <;> nlinarith only [sq_nonneg (e i - e k), sq_nonneg (e i + e k)]
    calc
      -(e i * e k * A i k) ≤ |e i * e k * A i k| := neg_le_abs _
      _ = |e i * e k| * |A i k| := abs_mul _ _
      _ ≤ (((e i)^2 + (e k)^2) / 2) * B :=
        mul_le_mul hy (hA i k) (abs_nonneg _) (by positivity)
      _ = (B / 2) * ((e i)^2 + (e k)^2) := by ring
  rw [← Finset.sum_neg_distrib]
  simp_rw [← Finset.sum_neg_distrib]
  calc
    ∑ i, ∑ k, -(e i * e k * A i k) ≤
        ∑ i, ∑ k, (B / 2) * ((e i)^2 + (e k)^2) := by
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => hb i k
    _ = 3 * B * (∑ i, (e i)^2) := by
      simp only [Fin.sum_univ_three]
      ring

theorem integrable_energy {e : Space → Vect} (h2 : ∀ i, MemLp (fun x => e x i) 2 measure) :
    Integrable (fun x => ∑ i, (e x i)^2) measure :=
  integrable_finsetSum _ (fun i _ => integrable_sq_L2 (h2 i))

theorem energy_nonneg (e : Space → Vect) : 0 ≤ energy e :=
  integral_nonneg fun _x => Finset.sum_nonneg fun _i _ => sq_nonneg _

theorem difference_energy_inequality
    {e de v U : Space → Vect} {q : Space → ℝ} {ν B : ℝ}
    (hν : 0 ≤ ν) (hB : 0 ≤ B)
    (he : SliceH2 e) (_hde : ∀ i, MemLp (fun x => de x i) 2 measure)
    (hv : ∀ i, ContDiff ℝ 1 (fun x => v x i))
    (hvp : ∀ i, periodic (fun x => v x i))
    (hU : ∀ i, ContDiff ℝ 1 (fun x => U x i))
    (hq : PressureH1 q)
    (hvb : ∀ x i, |v x i| ≤ B) (hDvb : ∀ x i, |D i (fun y => v y i) x| ≤ B)
    (hDUb : ∀ x i k, |D k (fun y => U y i) x| ≤ B)
    (hvdiv : ∀ x, div v x = 0) (hediv : ∀ x, div e x = 0)
    (hpde : ∀ x i,
      de x i + (∑ k, v x k * D k (fun y => e y i) x) +
        (∑ k, e x k * D k (fun y => U y i) x) =
        -D i q x + ν * lap (fun y => e y i) x) :
    work e de ≤ 3 * B * energy e := by
  have he1 (i : Fin 3) : ContDiff ℝ 1 (fun x => e x i) := (he.smooth i).of_le (by norm_num)
  let tr : Space → ℝ := fun x => ∑ i, ∑ k, v x k * e x i * D k (fun y => e y i) x
  let st : Space → ℝ := fun x => ∑ i, ∑ k, e x i * e x k * D k (fun y => U y i) x
  let pr : Space → ℝ := fun x => ∑ i, e x i * D i q x
  let la : Space → ℝ := fun x => ∑ i, e x i * lap (fun y => e y i) x
  have ht (i k : Fin 3) :
      Integrable (fun x => v x k * e x i * D k (fun y => e y i) x) measure := by
    simpa only [mul_assoc] using integrable_bdd_mul (hv k).continuous (fun x => hvb x k)
      (integrable_mul_L2 (he.square_integrable i) (he.derivative_square_integrable i k))
  have hs (i k : Fin 3) :
      Integrable (fun x => e x i * e x k * D k (fun y => U y i) x) measure := by
    simpa only [mul_comm] using integrable_bdd_mul (continuous_D (hU i) k)
      (fun x => hDUb x i k) (integrable_mul_L2 (he.square_integrable i) (he.square_integrable k))
  have hp (i : Fin 3) := integrable_mul_L2 (he.square_integrable i) (hq.derivative_square_integrable i)
  have hl (i : Fin 3) : Integrable (fun x => e x i * lap (fun y => e y i) x) measure := by
    simp only [lap, Finset.mul_sum]
    exact integrable_finsetSum _ (fun k _ =>
      integrable_mul_L2 (he.square_integrable i) (he.second_square_integrable i k k))
  have hti : Integrable tr measure :=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun k _ => ht i k))
  have hsi : Integrable st measure :=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun k _ => hs i k))
  have hpi : Integrable pr measure := integrable_finsetSum _ (fun i _ => hp i)
  have hli : Integrable la measure := integrable_finsetSum _ (fun i _ => hl i)
  have htr : (∫ x, tr x ∂measure) = 0 := by
    dsimp [tr]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun k _ => ht i k))]
    have hid (i : Fin 3) := integral_transport_energy (he1 i) hv (he.per i) hvp
      (he.square_integrable i) (he.derivative_square_integrable i) hvb hDvb hvdiv
    simp_rw [hid, Finset.sum_const_zero]
  have hpr : (∫ x, pr x ∂measure) = 0 :=
    integral_pressure_work he1 hq.smooth he.per hq.per he.square_integrable
      (fun i => he.derivative_square_integrable i i) hq.square_integrable
      hq.derivative_square_integrable hediv
  have hla : (∫ x, la x ∂measure) ≤ 0 := by
    dsimp [la]
    rw [integral_finsetSum _ (fun i _ => hl i)]
    apply Finset.sum_nonpos
    intro i _
    rw [integral_laplacian_energy (he.smooth i) (he.per i) (he.square_integrable i)
      (he.derivative_square_integrable i) (fun k => he.second_square_integrable i k k)]
    exact neg_nonpos.mpr (integral_nonneg fun x => Finset.sum_nonneg fun k _ => sq_nonneg _)
  have hb : -(∫ x, st x ∂measure) ≤ 3 * B * energy e := by
    rw [← integral_neg, energy, ← integral_const_mul]
    exact integral_mono hsi.neg ((integrable_energy he.square_integrable).const_mul _)
      (fun x => stretching_bound (e x) (fun i k => D k (fun y => U y i) x) hB (hDUb x))
  have hpoint (x : Space) :
      (∑ i, e x i * de x i) = -tr x - st x - pr x + ν * la x := by
    have hcomp (i : Fin 3) :
        e x i * de x i =
          -(∑ k, v x k * e x i * D k (fun y => e y i) x) -
          (∑ k, e x i * e x k * D k (fun y => U y i) x) -
          e x i * D i q x + ν * (e x i * lap (fun y => e y i) x) := by
      have hi := congrArg (fun r : ℝ => e x i * r) (hpde x i)
      simp only [mul_add, Finset.mul_sum, mul_neg] at hi
      have hswap : (∑ k, e x i * (v x k * D k (fun y => e y i) x)) =
          (∑ k, v x k * e x i * D k (fun y => e y i) x) := by
        apply Finset.sum_congr rfl; intro k _; ring
      simp_rw [hswap, ← mul_assoc] at hi
      simp only [lap, Fin.sum_univ_three] at hi ⊢
      nlinarith only [hi]
    simp only [hcomp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib, ← Finset.mul_sum, tr, st, pr, la]
  have hw : work e de = -(∫ x, st x ∂measure) + ν * (∫ x, la x ∂measure) := by
    change (∫ x, (∑ i, e x i * de x i) ∂measure) = _
    simp_rw [hpoint]
    rw [integral_add (f := fun x => -tr x - st x - pr x) (g := fun x => ν * la x)
        ((hti.neg.sub hsi).sub hpi) (hli.const_mul _),
      integral_sub (f := fun x => -tr x - st x) (g := pr) (hti.neg.sub hsi) hpi,
      integral_sub (f := fun x => -tr x) (g := st) hti.neg hsi, integral_neg,
      integral_const_mul, htr, hpr]
    ring
  rw [hw]
  exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hν hla)).trans hb

theorem continuous_slice {f : ℝ → Space → ℝ} {T t : ℝ}
    (hc : ContinuousOn (uncurry f) (Icc 0 T ×ˢ univ)) (ht : t ∈ Icc 0 T) :
    Continuous (f t) := by
  apply continuousOn_univ.mp
  exact hc.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun x _ => ⟨ht,mem_univ x⟩)

theorem continuous_time {f : ℝ → Space → ℝ} {T : ℝ}
    (hc : ContinuousOn (uncurry f) (Icc 0 T ×ˢ univ)) (x : Space) :
    ContinuousOn (fun t => f t x) (Icc 0 T) :=
  hc.comp (continuous_id.prodMk continuous_const).continuousOn
    (fun _ ht => ⟨ht,mem_univ x⟩)

theorem integral_continuous {f : ℝ → Space → ℝ} {T : ℝ}
    (hc : ContinuousOn (uncurry f) (Icc 0 T ×ˢ univ)) :
    ContinuousOn (fun t => ∫ x, f t x ∂measure) (Icc 0 T) := by
  obtain ⟨C,hC⟩ := ((isCompact_Icc : IsCompact (Icc (0:ℝ) T)).prod
    (isCompact_Icc : IsCompact (Icc (0 : Space) 1))).exists_bound_of_continuousOn
    (hc.mono (prod_mono Subset.rfl (subset_univ _)))
  apply continuousOn_of_dominated (bound := fun _ => C)
  · intro t ht
    exact (continuous_slice hc ht).aestronglyMeasurable
  · intro t ht
    exact (ae_restrict_mem measurableSet_Icc).mono (fun x hx => hC (t,x) ⟨ht,hx⟩)
  · exact integrable_const C
  · exact ae_of_all _ (fun x => continuous_time hc x)

theorem integral_hasDerivAt {f df : ℝ → Space → ℝ} {T t : ℝ}
    (hc : ContinuousOn (uncurry f) (Icc 0 T ×ˢ univ))
    (hdc : ContinuousOn (uncurry df) (Icc 0 T ×ˢ univ))
    (hd : ∀ s ∈ Icc 0 T, ∀ x, HasDerivWithinAt (fun r => f r x) (df s x) (Icc 0 T) s)
    (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun t => ∫ x, f t x ∂measure) (∫ x, df t x ∂measure) t := by
  obtain ⟨C,hC⟩ := ((isCompact_Icc : IsCompact (Icc (0:ℝ) T)).prod
    (isCompact_Icc : IsCompact (Icc (0 : Space) 1))).exists_bound_of_continuousOn
    (hdc.mono (prod_mono Subset.rfl (subset_univ _)))
  have hh := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := measure)
    (s := Ioo 0 T) (F := f) (F' := df) (bound := fun _ => C) (Ioo_mem_nhds ht.1 ht.2)
    (by filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
        exact (continuous_slice hc ⟨hr.1.le,hr.2.le⟩).aestronglyMeasurable)
    (integrable_continuous (continuous_slice hc ⟨ht.1.le,ht.2.le⟩))
    (continuous_slice hdc ⟨ht.1.le,ht.2.le⟩).aestronglyMeasurable
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
        intro r hr
        exact hC (r,x) ⟨⟨hr.1.le,hr.2.le⟩,hx⟩)
    (integrable_const C)
    (ae_of_all _ (fun x r hr => (hd r ⟨hr.1.le,hr.2.le⟩ x).hasDerivAt
      (Icc_mem_nhds hr.1 hr.2)))
  exact hh.2

end VelocityDetection.TorusClass
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_TorusClassContinuousOnEnergy
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.TorusClass
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators

theorem continuousOn_energy {e : ℝ → Space → Vect} {T : ℝ}
    (hc : ∀ i, ContinuousOn (fun q : ℝ × Space => e q.1 q.2 i) (Icc 0 T ×ˢ univ)) :
    ContinuousOn (fun t => energy (e t)) (Icc 0 T) :=
  integral_continuous (continuousOn_finsetSum _ (fun i _ => (hc i).pow 2))

theorem energy_hasDerivAt {e de : ℝ → Space → Vect} {T t : ℝ}
    (hc : ∀ i, ContinuousOn (fun q : ℝ × Space => e q.1 q.2 i) (Icc 0 T ×ˢ univ))
    (hdc : ∀ i, ContinuousOn (fun q : ℝ × Space => de q.1 q.2 i) (Icc 0 T ×ˢ univ))
    (hd : ∀ s ∈ Icc 0 T, ∀ x i,
      HasDerivWithinAt (fun r => e r x i) (de s x i) (Icc 0 T) s)
    (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun t => energy (e t)) (2*work (e t) (de t)) t := by
  have hder (s : ℝ) (hs : s ∈ Icc 0 T) (x : Space) :
      HasDerivWithinAt (fun r => ∑ i, (e r x i)^2)
        (2 * ∑ i, e s x i * de s x i) (Icc 0 T) s := by
    have hh := HasDerivWithinAt.sum (u := Finset.univ) (fun i _ => (hd s hs x i).pow 2)
    convert hh using 1 <;> first | (with_reducible_and_instances rfl) | (try rfl)
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Finset.mul_sum, mul_assoc]
  have hh := integral_hasDerivAt (f := fun s x => ∑ i, (e s x i)^2)
    (df := fun s x => 2 * ∑ i, e s x i * de s x i)
    (continuousOn_finsetSum _ (fun i _ => (hc i).pow 2))
    ((continuousOn_finsetSum _ (fun i _ => (hc i).mul (hdc i))).const_mul 2) hder ht
  simpa only [energy,work,integral_const_mul] using hh

theorem energy_eq_L2 (e : Space → Vect) (E : Fin 3 → L2Space)
    (hE : ∀ i, (fun x => E i x) =ᵐ[measure] (fun x => e x i)) :
    energy e = ∑ i, ‖E i‖^2 := by
  have h2 (i : Fin 3) : MemLp (fun x => e x i) 2 measure := (memLp_congr_ae (hE i)).mp (Lp.memLp (E i))
  rw [energy, integral_finsetSum _ (fun i _ => integrable_sq_L2 (h2 i))]
  apply Finset.sum_congr rfl
  intro i _
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hE i] with x hx
  simp [hx, sq]

theorem periodic_eq_zero_of_ae {f : Space → ℝ} (hf : Continuous f) (hp : periodic f)
    (hz : f =ᵐ[measure] 0) : ∀ x, f x = 0 := by
  have hclosure : Icc (0 : Space) 1 ⊆ closure (interior (Icc (0 : Space) 1)) := by
    have hcube : Icc (0 : Space) 1 = univ.pi (fun _ : Fin 3 => Icc (0:ℝ) 1) := by
      ext x
      simp only [mem_Icc,Pi.le_def,Pi.zero_apply,Pi.one_apply,mem_univ_pi]
      exact forall_and.symm
    rw [hcube,interior_pi_set (finite_univ),closure_pi_set]
    simp only [closure_interior_Icc (by norm_num : (0:ℝ) ≠ 1)]
    exact Subset.rfl
  have hzero := Measure.eqOn_of_ae_eq hz hf.continuousOn continuousOn_const hclosure
  intro X
  let Y : Space := fun i => Int.fract (X i)
  have hY : Y ∈ Icc (0 : Space) 1 :=
    ⟨fun i => Int.fract_nonneg _,fun i => (Int.fract_lt_one _).le⟩
  have hXY : PeriodicSpace.cover X = PeriodicSpace.cover Y := by
    apply Periodization.cover_eq_iff.mpr
    refine ⟨fun i => ⌊X i⌋,?_⟩
    ext i
    exact (sub_add_cancel _ _).symm
  exact (hp hXY).trans (hzero hY)

theorem eq_zero_of_energy_zero {e : Space → Vect} (he : ∀ i, Continuous (fun x => e x i))
    (hp : ∀ i, periodic (fun x => e x i)) (h2 : ∀ i, MemLp (fun x => e x i) 2 measure)
    (hz : energy e = 0) : ∀ x, e x = 0 := by
  let E : Fin 3 → L2Space := fun i => (h2 i).toLp (fun x => e x i)
  have hE (i : Fin 3) : (fun x => E i x) =ᵐ[measure] (fun x => e x i) := (h2 i).coeFn_toLp
  have hsum : ∑ i, ‖E i‖^2 = 0 := (energy_eq_L2 e E hE).symm.trans hz
  have hnorm (i : Fin 3) : E i = 0 := by
    have hsq := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖E j‖)).mp hsum i (Finset.mem_univ i)
    apply norm_eq_zero.mp
    nlinarith only [hsq, norm_nonneg (E i)]
  intro x
  ext i
  exact periodic_eq_zero_of_ae (he i) (hp i)
    ((hE i).symm.trans (by simpa only [hnorm i] using Lp.coeFn_zero ℝ 2 measure)) x

theorem difference_zero
    {e de v U : ℝ → Space → Vect} {q : ℝ → Space → ℝ}
    {ν B T : ℝ}
    (hT : 0 ≤ T) (hν : 0 ≤ ν) (hB : 0 ≤ B)
    (he : ∀ t ∈ Icc 0 T, SliceH2 (e t))
    (hv : ∀ t ∈ Icc 0 T, ∀ i, ContDiff ℝ 1 (fun x => v t x i))
    (hvp : ∀ t ∈ Icc 0 T, ∀ i, periodic (fun x => v t x i))
    (hU : ∀ t ∈ Icc 0 T, ∀ i, ContDiff ℝ 1 (fun x => U t x i))
    (hq : ∀ t ∈ Icc 0 T, PressureH1 (q t))
    (hvb : ∀ t ∈ Icc 0 T, ∀ x i, |v t x i| ≤ B)
    (hDvb : ∀ t ∈ Icc 0 T, ∀ x i, |D i (fun y => v t y i) x| ≤ B)
    (hDUb : ∀ t ∈ Icc 0 T, ∀ x i k, |D k (fun y => U t y i) x| ≤ B)
    (hvdiv : ∀ t ∈ Icc 0 T, ∀ x, div (v t) x = 0)
    (hediv : ∀ t ∈ Icc 0 T, ∀ x, div (e t) x = 0)
    (hpde : ∀ t ∈ Icc 0 T, ∀ x i,
      de t x i + (∑ k, v t x k * D k (fun y => e t y i) x) +
        (∑ k, e t x k * D k (fun y => U t y i) x) =
        -D i (q t) x + ν * lap (fun y => e t y i) x)
    (hc : ∀ i, ContinuousOn (fun r : ℝ × Space => e r.1 r.2 i) (Icc 0 T ×ˢ univ))
    (hdc : ∀ i, ContinuousOn (fun r : ℝ × Space => de r.1 r.2 i) (Icc 0 T ×ˢ univ))
    (hder : ∀ t ∈ Icc 0 T, ∀ x i,
      HasDerivWithinAt (fun s => e s x i) (de t x i) (Icc 0 T) t)
    (h0 : ∀ x, e 0 x = 0) : ∀ t ∈ Icc 0 T, ∀ x, e t x = 0 := by
  have hderF (t : ℝ) (ht : t ∈ Ioo 0 T) :
      HasDerivAt (fun t => energy (e t)) (2 * work (e t) (de t)) t :=
    energy_hasDerivAt hc hdc hder ht
  have hb (t : ℝ) (ht : t ∈ Ioo 0 T) : 2 * work (e t) (de t) ≤ (6*B) * energy (e t) := by
    have ht' : t ∈ Icc 0 T := ⟨ht.1.le, ht.2.le⟩
    have hde (i : Fin 3) : MemLp (fun x => de t x i) 2 measure :=
      memLp_continuous (continuous_slice (f := fun t x => de t x i) (hdc i) ht') 2
    have hh := difference_energy_inequality hν hB (he t ht') hde (hv t ht') (hvp t ht')
      (hU t ht') (hq t ht') (hvb t ht') (hDvb t ht') (hDUb t ht') (hvdiv t ht')
      (hediv t ht') (hpde t ht')
    nlinarith only [hh]
  have hz := Cylinder.energy_gronwall_zero hT (continuousOn_energy hc) hderF hb
    (show energy (e 0) = 0 by simp [energy, h0]) (fun t _ => energy_nonneg (e t))
  intro t ht
  exact eq_zero_of_energy_zero (fun i => ((he t ht).smooth i).continuous) (he t ht).per
    (he t ht).square_integrable (hz t ht)

theorem lap_sub {f g : Space → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (x : Space) : lap (fun y => f y - g y) x = lap f x - lap g x := by
  have hd : ∀ i, D i (fun y => f y - g y) = fun y => D i f y - D i g y :=
    fun i => funext (D_sub (hf.differentiable (by norm_num)) (hg.differentiable (by norm_num)) i)
  simp only [lap, hd, D_sub ((contDiff_D hf _).differentiable (by norm_num))
    ((contDiff_D hg _).differentiable (by norm_num)), Finset.sum_sub_distrib]

theorem SliceH2.sub {v U : Space → Vect} (hv : SliceH2 v) (hU : SliceH2 U) :
    SliceH2 (fun x i => v x i - U x i) := by
  have hd (i k : Fin 3) : D k (fun x => v x i - U x i) =
      fun x => D k (fun y => v y i) x - D k (fun y => U y i) x :=
    funext (D_sub ((hv.smooth i).differentiable (by norm_num))
      ((hU.smooth i).differentiable (by norm_num)) k)
  refine ⟨fun i => (hv.smooth i).sub (hU.smooth i),
    fun i => periodic_sub (hv.per i) (hU.per i),
    fun i => (hv.square_integrable i).sub (hU.square_integrable i), ?_, ?_⟩
  · intro i k
    rw [hd]
    exact (hv.derivative_square_integrable i k).sub (hU.derivative_square_integrable i k)
  · intro i k l
    rw [hd]
    change MemLp (fun x => D l (fun y => D k (fun z => v z i) y - D k (fun z => U z i) y) x) 2 measure
    simp_rw [D_sub ((contDiff_D (hv.smooth i) k).differentiable (by norm_num))
      ((contDiff_D (hU.smooth i) k).differentiable (by norm_num))]
    exact (hv.second_square_integrable i k l).sub (hU.second_square_integrable i k l)

theorem PressureH1.sub {p q : Space → ℝ} (hp : PressureH1 p) (hq : PressureH1 q) :
    PressureH1 (fun x => p x - q x) := by
  refine ⟨hp.smooth.sub hq.smooth, periodic_sub hp.per hq.per,
    hp.square_integrable.sub hq.square_integrable, ?_⟩
  intro k
  change MemLp (fun x => D k (fun y => p y - q y) x) 2 measure
  simp_rw [D_sub (hp.smooth.differentiable (by norm_num))
    (hq.smooth.differentiable (by norm_num))]
  exact (hp.derivative_square_integrable k).sub (hq.derivative_square_integrable k)

theorem fderiv_eq_zero_of_D_eq_zero {q : Space → ℝ} {x : Space}
    (hq : ∀ i, D i q x = 0) : fderiv ℝ q x = 0 := by
  apply ContinuousLinearMap.ext
  intro y
  have hy : y = y 0 • frame 0 + y 1 • frame 1 + y 2 • frame 2 := by
    ext i
    fin_cases i <;> simp [frame]
  change fderiv ℝ q x y = 0
  rw [hy]
  dsimp only [D] at hq
  simp only [map_add, map_smul, hq, smul_zero, add_zero]

theorem pressure_zero_of_gradient_zero {q : Space → ℝ}
    (hq : Differentiable ℝ q) (hmean : (∫ x, q x ∂measure) = 0)
    (hD : ∀ x i, D i q x = 0) : ∀ x, q x = 0 := by
  have hconst : q = fun _ => q 0 := funext fun x =>
    is_const_of_fderiv_eq_zero hq (fun x => fderiv_eq_zero_of_D_eq_zero (hD x)) x 0
  rw [hconst] at hmean
  have h0 : q 0 = 0 := by simpa only [integral_const,probReal_univ,one_smul] using hmean
  intro x
  rw [hconst,h0]

theorem unique_velocity_and_pressure
    {u du v dv f : ℝ → Space → Vect} {p q : ℝ → Space → ℝ} {T ν : ℝ}
    (hT : 0 < T) (hν : 0 ≤ ν)
    (hu : EnergyRegularOn u du p T) (hv : EnergyRegularOn v dv q T)
    (hupde : solvesOn ν f u du p T) (hvpde : solvesOn ν f v dv q T)
    (h0 : ∀ x, v 0 x = u 0 x) :
    (∀ t ∈ Icc 0 T, ∀ x, v t x = u t x) ∧
    (∀ t ∈ Icc 0 T, ∀ x, q t x = p t x) := by
  rcases hu.bounded with ⟨BU, hBU, hUb, hDUb⟩
  rcases hv.bounded with ⟨BV, hBV, hVb, hDVb⟩
  let e : ℝ → Space → Vect := fun t x i => v t x i - u t x i
  let de : ℝ → Space → Vect := fun t x i => dv t x i - du t x i
  let r : ℝ → Space → ℝ := fun t x => q t x - p t x
  have hd (t : ℝ) (ht : t ∈ Icc 0 T) (x : Space) (i k : Fin 3) :
      D k (fun y => e t y i) x =
        D k (fun y => v t y i) x - D k (fun y => u t y i) x :=
    D_sub ((hv.space t ht).smooth i |>.differentiable (by norm_num))
      ((hu.space t ht).smooth i |>.differentiable (by norm_num)) k x
  have hediv (t : ℝ) (ht : t ∈ Icc 0 T) (x : Space) : div (e t) x = 0 := by
    simp only [div, hd t ht, Finset.sum_sub_distrib]
    change div (v t) x - div (u t) x = 0
    rw [hvpde.1 t ht, hupde.1 t ht, sub_self]
  have hePDE (t : ℝ) (ht : t ∈ Icc 0 T) (x : Space) (i : Fin 3) :
      de t x i + (∑ k, v t x k * D k (fun y => e t y i) x) +
        (∑ k, e t x k * D k (fun y => u t y i) x) =
        -D i (r t) x + ν * lap (fun y => e t y i) x := by
    have huv := hupde.2 t ht x i
    have hvv := hvpde.2 t ht x i
    simp only [hd t ht]
    change dv t x i - du t x i +
      (∑ k, v t x k * (D k (fun y => v t y i) x - D k (fun y => u t y i) x)) +
      (∑ k, (v t x k - u t x k) * D k (fun y => u t y i) x) =
      -D i (fun y => q t y - p t y) x + ν * lap (fun y => v t y i - u t y i) x
    rw [lap_sub ((hv.space t ht).smooth i) ((hu.space t ht).smooth i),
      D_sub ((hv.pressure t ht).smooth.differentiable (by norm_num))
        ((hu.pressure t ht).smooth.differentiable (by norm_num))]
    simp only [Fin.sum_univ_three] at huv hvv ⊢
    linear_combination hvv - huv
  have he : ∀ t ∈ Icc 0 T, ∀ x, e t x = 0 := by
    apply difference_zero (B := BV + BU) hT.le hν (add_nonneg hBV hBU)
      (fun t ht => (hv.space t ht).sub (hu.space t ht))
      (fun t ht i => ((hv.space t ht).smooth i).of_le (by norm_num))
      (fun t ht => (hv.space t ht).per)
      (fun t ht i => ((hu.space t ht).smooth i).of_le (by norm_num))
      (fun t ht => (hv.pressure t ht).sub (hu.pressure t ht))
      (fun t ht x i => (hVb t ht x i).trans (le_add_of_nonneg_right hBU))
      (fun t ht x i => (hDVb t ht x i i).trans (le_add_of_nonneg_right hBU))
      (fun t ht x i k => (hDUb t ht x i k).trans (le_add_of_nonneg_left hBV))
      hvpde.1 hediv hePDE (fun i => (hv.joint i).sub (hu.joint i))
      (fun i => (hv.derivative_joint i).sub (hu.derivative_joint i))
    · intro t ht x i
      exact (hv.pointwise_time t ht x i).sub (hu.pointwise_time t ht x i)
    · intro x
      ext i
      simp [h0 x]
  have hvel (t : ℝ) (ht : t ∈ Icc 0 T) (x : Space) : v t x = u t x := by
    ext i
    exact sub_eq_zero.mp (congrFun (he t ht x) i)
  refine ⟨hvel, ?_⟩
  intro t ht
  have hslice : v t = u t := funext (hvel t ht)
  have htime (x : Space) (i : Fin 3) : dv t x i = du t x i := by
    have hh := (hu.pointwise_time t ht x i).congr
      (fun s hs => congrFun (hvel s hs x) i) (congrFun (hvel t ht x) i)
    exact ((hv.pointwise_time t ht x i).derivWithin (uniqueDiffOn_Icc hT t ht)).symm.trans
      (hh.derivWithin (uniqueDiffOn_Icc hT t ht))
  have hgrad (x : Space) (i : Fin 3) : D i (fun y => q t y - p t y) x = 0 := by
    have h1 := hupde.2 t ht x i
    have h2 := hvpde.2 t ht x i
    rw [htime, hslice] at h2
    rw [D_sub ((hv.pressure t ht).smooth.differentiable (by norm_num))
      ((hu.pressure t ht).smooth.differentiable (by norm_num))]
    linarith only [h1, h2]
  have hpq := (hv.pressure t ht).sub (hu.pressure t ht)
  have hh := pressure_zero_of_gradient_zero (hpq.smooth.differentiable (by norm_num))
    (by rw [integral_sub (integrable_continuous (hv.pressure t ht).smooth.continuous)
        (integrable_continuous (hu.pressure t ht).smooth.continuous),
      hv.pressure_mean t ht, hu.pressure_mean t ht,sub_self]) hgrad
  intro x
  exact sub_eq_zero.mp (hh x)

theorem SliceH2.of_smooth_periodic {u : Space → Vect}
    (hs : ∀ i, ContDiff ℝ 2 (fun x => u x i))
    (hp : FactorsThrough u PeriodicSpace.cover) : SliceH2 u :=
  ⟨hs,fun i _ _ h => congrFun (hp h) i,fun i => memLp_continuous (hs i).continuous 2,
    fun i k => memLp_continuous (contDiff_D (hs i) k).continuous 2,
    fun i k l => memLp_continuous (continuous_D (contDiff_D (hs i) k) l) 2⟩

theorem PressureH1.of_smooth_periodic {p : Space → ℝ}
    (hs : ContDiff ℝ 1 p) (hp : periodic p) : PressureH1 p :=
  ⟨hs,hp,memLp_continuous hs.continuous 2,fun i => memLp_continuous (continuous_D hs i) 2⟩

theorem finite_cylinder_bound {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → Space → E} {T : ℝ}
    (hc : ContinuousOn (uncurry f) (Icc 0 T ×ˢ univ))
    (hp : ∀ t ∈ Icc 0 T, FactorsThrough (f t) PeriodicSpace.cover) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ x, ‖f t x‖ ≤ C := by
  obtain ⟨C,hC⟩ := ((isCompact_Icc : IsCompact (Icc (0:ℝ) T)).prod
    (isCompact_Icc : IsCompact (Icc (0 : Space) 1))).exists_bound_of_continuousOn
    (hc.mono (prod_mono Subset.rfl (subset_univ _)))
  refine ⟨max 0 C,le_max_left _ _,?_⟩
  intro t ht X
  let Y : Space := fun i => Int.fract (X i)
  have hXY : PeriodicSpace.cover X = PeriodicSpace.cover Y := by
    apply Periodization.cover_eq_iff.mpr
    refine ⟨fun i => ⌊X i⌋,?_⟩
    ext i
    exact (sub_add_cancel _ _).symm
  rw [hp t ht hXY]
  exact (hC (t,Y) ⟨ht,⟨fun i => Int.fract_nonneg _,fun i => (Int.fract_lt_one _).le⟩⟩).trans
    (le_max_right _ _)

theorem ComparisonClass.bounds {u : VectorField 3} {p : ScalarField 3}
    (h : ComparisonClass u p) {T : ℝ} (hT : 0 < T) :
    ∃ B : ℝ, 0 ≤ B ∧
    (∀ t ∈ Icc 0 T, ∀ x i, |u t x i| ≤ B) ∧
    (∀ t ∈ Icc 0 T, ∀ x i k, |D k (fun y => u t y i) x| ≤ B) := by
  obtain ⟨B₁,hB₁,hb₁⟩ := finite_cylinder_bound
    (continuousOn_pi.mpr (h.velocity_continuous T hT))
    (fun t ht => h.velocity_periodic t ht.1)
  obtain ⟨B₂,hB₂,hb₂⟩ := finite_cylinder_bound
    (f := fun t x i k => D k (fun y => u t y i) x)
    (continuousOn_pi.mpr (fun i => continuousOn_pi.mpr (h.gradient_continuous T hT i)))
    (fun t ht X Y hXY => funext (fun i => funext (fun k =>
      periodic_D ((h.velocity_slices t ht.1 i).differentiable (by norm_num))
        (fun _ _ hxy => congrFun (h.velocity_periodic t ht.1 hxy) i) k hXY)))
  refine ⟨B₁+B₂,add_nonneg hB₁ hB₂,?_,?_⟩
  · intro t ht x i
    exact (norm_le_pi_norm (u t x) i).trans ((hb₁ t ht x).trans (le_add_of_nonneg_right hB₂))
  · intro t ht x i k
    exact ((norm_le_pi_norm (fun k => D k (fun y => u t y i) x) k).trans
      (norm_le_pi_norm (fun i k => D k (fun y => u t y i) x) i)).trans
      ((hb₂ t ht x).trans (le_add_of_nonneg_left hB₁))

theorem ComparisonClass.energyRegularOn {u : VectorField 3} {p : ScalarField 3}
    (h : ComparisonClass u p) {T : ℝ} (hT : 0 < T) : EnergyRegularOn u (dt u) p T :=
  ⟨fun t ht => SliceH2.of_smooth_periodic (h.velocity_slices t ht.1) (h.velocity_periodic t ht.1),
    fun t ht => PressureH1.of_smooth_periodic (h.pressure_slices t ht.1) (h.pressure_periodic t ht.1),
    fun t ht => h.pressure_mean t ht.1,
    fun t ht x i => (h.time_derivative t ht.1 x i).mono Icc_subset_Ici_self,
    h.velocity_continuous T hT,h.time_continuous T hT,h.bounds hT⟩

theorem spatialD_eq {F : ScalarField 3} {t : ℝ}
    (hf : Differentiable ℝ (F t)) (i : Fin 3) (X : Space) :
    spatialD i F t X = D i (F t) X :=
  SpatialCalculus.partialD_eq_fderiv i hf X

theorem second_spatialD_eq {F : ScalarField 3} {t : ℝ}
    (hf : ContDiff ℝ 2 (F t)) (i k : Fin 3) (X : Space) :
    spatialD i (spatialD k F) t X = D i (D k (F t)) X := by
  change deriv (fun s => spatialD k F t (update X i s)) (X i) = _
  simp_rw [spatialD_eq (hf.differentiable (by norm_num))]
  exact spatialD_eq (F := fun _ => D k (F t)) (t := t)
    ((contDiff_D hf k).differentiable (by norm_num)) i X

theorem laplacian_eq {F : ScalarField 3} {t : ℝ}
    (hf : ContDiff ℝ 2 (F t)) (X : Space) : laplacian F t X = lap (F t) X := by
  simp only [laplacian,lap,second_spatialD_eq hf]

theorem ComparisonClass.solvesOn {ν : ℝ} {u f : VectorField 3} {p : ScalarField 3}
    (h : ComparisonClass u p) (hNS : NavierStokes ν u p f) (T : ℝ) :
    solvesOn ν f u (dt u) p T := by
  have hd (t : ℝ) (ht : 0 ≤ t) (i k : Fin 3) (X : Space) :
      spatialD k (fun s y => u s y i) t X = D k (fun y => u t y i) X :=
    spatialD_eq (F := fun s y => u s y i) (t := t)
      ((h.velocity_slices t ht i).differentiable (by norm_num)) k X
  have hl (t : ℝ) (ht : 0 ≤ t) (i : Fin 3) (X : Space) :
      laplacian (fun s y => u s y i) t X = lap (fun y => u t y i) X :=
    laplacian_eq (F := fun s y => u s y i) (h.velocity_slices t ht i) X
  refine ⟨?_,?_⟩
  · intro t ht X
    have hh := hNS.2.1 t ht.1 X
    simpa only [divergence,hd t ht.1] using hh
  · intro t ht X i
    have hh := hNS.1 t ht.1 X i
    simpa only [advection,hd t ht.1,
      spatialD_eq ((h.pressure_slices t ht.1).differentiable (by norm_num)),
      hl t ht.1,timeD,dt] using hh

theorem comparison_unique {ν : ℝ} {f u v : VectorField 3} {p q : ScalarField 3}
    (hν : 0 ≤ ν) (hu : ComparisonClass u p) (hv : ComparisonClass v q)
    (H : NavierStokes ν u p f) (G : NavierStokes ν v q f) :
    ∀ t ≥ 0, (∀ x, v t x = u t x) ∧ (∀ x, q t x = p t x) := by
  intro t ht
  have hT : 0 < t+1 := by linarith only [ht]
  have hh := unique_velocity_and_pressure hT hν (hu.energyRegularOn hT)
    (hv.energyRegularOn hT) (hu.solvesOn H _) (hv.solvesOn G _)
    (fun x => (G.2.2 x).trans (H.2.2 x).symm)
  exact ⟨hh.1 t ⟨ht,by linarith⟩,hh.2 t ⟨ht,by linarith⟩⟩

end VelocityDetection.TorusClass
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_TorusClassSmoothSlice
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.TorusClass
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators

theorem smooth_slice {F : ScalarField 3} (hf : ContDiff ℝ ∞ (uncurry F)) (t : ℝ) :
    ContDiff ℝ ∞ (F t) := hf.comp (contDiff_const.prodMk contDiff_id)

theorem D_joint {F : ScalarField 3} (hf : ContDiff ℝ ∞ (uncurry F)) (i : Fin 3) :
    (fun q : ℝ × Space => D i (F q.1) q.2) =
      JointCalculus.dAlong (0,Pi.single i 1) (uncurry F) := by
  funext q
  rw [← spatialD_eq ((smooth_slice hf q.1).differentiable (by simp)),
    JointCalculus.spatialD_eq hf]

@[fun_prop] theorem contDiff_joint_D {F : ScalarField 3}
    (hf : ContDiff ℝ ∞ (uncurry F)) (i : Fin 3) :
    ContDiff ℝ ∞ (fun q : ℝ × Space => D i (F q.1) q.2) := by
  rw [D_joint hf i]
  exact JointCalculus.contDiff_dAlong _ hf

theorem ComparisonClass.of_smooth {u : VectorField 3} {p : ScalarField 3}
    (hu : ContDiff ℝ ∞ (uncurry u)) (hp : ContDiff ℝ ∞ (uncurry p))
    (hup : ∀ t ≥ 0, FactorsThrough (u t) PeriodicSpace.cover)
    (hpp : ∀ t ≥ 0, periodic (p t))
    (hm : ∀ t ≥ 0, (∫ x, p t x ∂measure) = 0) : ComparisonClass u p := by
  have hs (i : Fin 3) : ContDiff ℝ ∞ (uncurry (fun t X => u t X i)) :=
    (contDiff_apply ℝ ℝ i).comp hu
  refine ⟨?_,?_,hup,hpp,hm,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t _ i
    exact (smooth_slice (hs i) t).of_le (by exact WithTop.coe_le_coe.mpr le_top)
  · intro t _
    exact (smooth_slice hp t).of_le (by exact WithTop.coe_le_coe.mpr le_top)
  · intro t ht X i
    have hh : ContDiff ℝ ∞ (fun s : ℝ => u s X i) :=
      (hs i).comp (contDiff_id.prodMk contDiff_const)
    exact (hh.differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) t).differentiableWithinAt.hasDerivWithinAt
  · intro T _ i
    exact (hs i).continuous.continuousOn
  · intro T _ i
    apply (JointCalculus.contDiff_dAlong (1,0) (hs i)).continuous.continuousOn.congr
    intro q hq
    exact JointCalculus.timeD_eq (hs i) hq.1.1 q.2
  · intro T _ i k
    exact (contDiff_joint_D (hs i) k).continuous.continuousOn
  · intro T _ i k l
    exact (contDiff_joint_D (F := fun t X => D k (fun y => u t y i) X)
      (contDiff_joint_D (hs i) k) l).continuous.continuousOn
  · intro T _
    exact hp.continuous.continuousOn
  · intro T _ i
    exact (contDiff_joint_D hp i).continuous.continuousOn

end VelocityDetection.TorusClass
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_BurstTotalComparisonClass
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.BurstTotal
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators
open ChartRouting BurstSchedule Periodization
variable (A : RoutingData) (ν : ℝ)

theorem comparisonClass (hν : 0 < ν) (q : ℕ) :
    TorusClass.ComparisonClass (velocity A ν hν q) (fun _ _ => 0) :=
  TorusClass.ComparisonClass.of_smooth (contDiff_velocity A ν hν q) contDiff_const
    (fun t _ => velocity_periodic A ν hν q t) (fun _ _ _ _ _ => rfl) (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)

theorem unique (hν : 0 < ν) (q : ℕ) {v : VectorField 3} {p : ScalarField 3}
    (hv : TorusClass.ComparisonClass v p) (hNS : NavierStokes ν v p (force A ν q)) :
    ∀ t ≥ 0, (∀ x, v t x = velocity A ν hν q t x) ∧ (∀ x, p t x = 0) :=
  TorusClass.comparison_unique hν.le (comparisonClass A ν hν q) hv (navierStokes A ν hν q) hNS

end VelocityDetection.BurstTotal
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_MachineTorus
attribute [-simp] _root_.OAI.VelocityDetection.Effective.ArrayRecipe.eval_path _root_.OAI.VelocityDetection.Effective.ArrayRecipe.eval_sign _root_.OAI.VelocityDetection.Effective.ChartRecipe.cast_radius _root_.OAI.VelocityDetection.Effective.ChartRecipe.cast_scale _root_.OAI.VelocityDetection.Effective.ChartRecipe.cast_targetHeight _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_clock _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_duration _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_initial _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_localTime _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_path _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_weight
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.MachineTorus
open Set Function MeasureTheory
open scoped Topology ContDiff BigOperators
open Turing Stacks ChartRouting
variable {b N : ℕ} [NeZero b] [NeZero N]

theorem trace_active (M : TM0.Machine (Fin b) (Fin N)) (w : List (Fin b)) :
    (correctnessTrace M w).stopped 0 = false := by
  change (lookup (NeZero.pos b) (MachineHistory.table M) (MachineHistory.initial w)).isNone = false
  simpa using MachineHistory.initial_active M w

theorem contDiff_force (ν : ℝ) (hν : 0 < ν) (M : TM0.Machine (Fin b) (Fin N))
    (w : List (Fin b)) : ContDiff ℝ ∞ (uncurry (force ν M w)) :=
  BurstTotal.contDiff_force (data M w) ν hν.le _

theorem force_periodic (ν : ℝ) (hν : 0 < ν) (M : TM0.Machine (Fin b) (Fin N))
    (w : List (Fin b)) (t : ℝ) : FactorsThrough (force ν M w t) PeriodicSpace.cover :=
  BurstTotal.force_periodic (data M w) ν hν.le _ t

theorem bounded_force (ν : ℝ) (hν : 0 < ν) (M : TM0.Machine (Fin b) (Fin N))
    (w : List (Fin b)) (T : ℝ) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0:ℝ) T, ∀ X,
      ‖iteratedFDeriv ℝ d (uncurry (force ν M w)) (t,X)‖ ≤ C :=
  BurstTotal.force_finite_derivative_bounds (data M w) ν hν.le _ T d

theorem force_support (ν : ℝ) (M : TM0.Machine (Fin b) (Fin N)) (w : List (Fin b))
    (t : ℝ) (X : Coord 3)
    (hX : PeriodicSpace.cover (horizontal X) ∉ PeriodicSpace.cover '' chartSet) :
    force ν M w t X = 0 := by
  let tr := correctnessTrace M w
  exact BurstTotal.force_support (data M w) ν _ (tr.instruction 0 (trace_active M w))
    (tr.source_eq 0 (trace_active M w)) t X hX

theorem contDiff_velocity (ν : ℝ) (hν : 0 < ν) (M : TM0.Machine (Fin b) (Fin N))
    (w : List (Fin b)) : ContDiff ℝ ∞ (uncurry (velocity ν hν M w)) :=
  BurstTotal.contDiff_velocity (data M w) ν hν _

theorem comparisonClass (ν : ℝ) (hν : 0 < ν) (M : TM0.Machine (Fin b) (Fin N))
    (w : List (Fin b)) : TorusClass.ComparisonClass (velocity ν hν M w) (fun _ _ => 0) :=
  BurstTotal.comparisonClass (data M w) ν hν _

theorem navierStokes (ν : ℝ) (hν : 0 < ν) (M : TM0.Machine (Fin b) (Fin N))
    (w : List (Fin b)) : NavierStokes ν (velocity ν hν M w) (fun _ _ => 0) (force ν M w) :=
  BurstTotal.navierStokes (data M w) ν hν _

theorem unique (ν : ℝ) (hν : 0 < ν) (M : TM0.Machine (Fin b) (Fin N))
    (w : List (Fin b)) {v : VectorField 3} {p : ScalarField 3}
    (hv : TorusClass.ComparisonClass v p) (hNS : NavierStokes ν v p (force ν M w)) :
    ∀ t ≥ 0, (∀ x, v t x = velocity ν hν M w t x) ∧ (∀ x, p t x = 0) :=
  BurstTotal.unique (data M w) ν hν _ hv hNS

theorem detection (ν : ℝ) (hν : 0 < ν) (M : TM0.Machine (Fin b) (Fin N))
    (w : List (Fin b)) : Observation.torusEvent (velocity ν hν M w) ↔ (TM0.eval M w).Dom :=
  (BurstTotal.detection (data M w) ν (correctnessTrace M w) hν (trace_active M w)).trans
    ((HistoryRouting.trace_stops_iff (by omega : 0 < N+1) (NeZero.pos b) (MachineHistory.table M)
      w.length (MachineHistory.initial w) (MachineHistory.initial_fits (NeZero.pos b) w)).trans
        (MachineHistory.halts_iff M w))

theorem analytic_result_oai (ν : ℝ) (hν : 0 < ν)
    (M : TM0.Machine (Fin b) (Fin N)) (w : List (Fin b)) :
    ContDiff ℝ ∞ (uncurry (force ν M w)) ∧
    (∀ t, FactorsThrough (force ν M w t) PeriodicSpace.cover) ∧
    (∃ K : Set (Coord 2), IsCompact K ∧ (∀ X ∈ K, ∀ i, X i ∈ Ioo (0:ℝ) 1) ∧
      ∀ t X, PeriodicSpace.cover (horizontal X) ∉ PeriodicSpace.cover '' K → force ν M w t X = 0) ∧
    (∀ T d, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0:ℝ) T, ∀ X,
      ‖iteratedFDeriv ℝ d (uncurry (force ν M w)) (t,X)‖ ≤ C) ∧
    ∃ u : VectorField 3,
      ContDiff ℝ ∞ (uncurry u) ∧ TorusClass.ComparisonClass u (fun _ _ => 0) ∧
      NavierStokes ν u (fun _ _ => 0) (force ν M w) ∧
      (Observation.torusEvent u ↔ (TM0.eval M w).Dom) ∧
      ∀ (v : VectorField 3) (p : ScalarField 3), TorusClass.ComparisonClass v p →
        NavierStokes ν v p (force ν M w) →
        ∀ t ≥ 0, (∀ X, v t X = u t X) ∧ (∀ X, p t X = 0) :=
  ⟨contDiff_force ν hν M w, force_periodic ν hν M w,
    ⟨chartSet,compact_chartSet,fun _ h => chartSet_interior h,force_support ν M w⟩,
    bounded_force ν hν M w, velocity ν hν M w, contDiff_velocity ν hν M w,
    comparisonClass ν hν M w,navierStokes ν hν M w,detection ν hν M w,
    fun _ _ => unique ν hν M w⟩

end VelocityDetection.MachineTorus
end

end OAI
end

theorem solution : type_of% @OAI.VelocityDetection.MachineTorus.analytic_result_oai := @OAI.VelocityDetection.MachineTorus.analytic_result_oai
