-- Prove2me | solution 1 for OAI.VelocityDetection.MildScalar.hasDerivWithinAt_globalJets
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T09:45:52.706571+00:00
-- url     : https://prove2.me/submissions/a183b6be-55c7-4ee0-8271-1000bc2ae8d4

import Mathlib
import Definitions.hex_94.hex_e7.Def_NavierStokesVelocity
import Definitions.hex_c7.hex_42.Def_OAIQ539Nsv002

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
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_IntegrableSumNormed
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology

theorem integrable_sum_normed {α E ι : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] [Fintype ι] {f : ι → α → E}
    (hf : ∀ i, Integrable (f i) μ) : Integrable (fun x => ∑ i, f i x) μ :=
  integrable_finsetSum _ (fun i _ => hf i)

end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_TailJets
attribute [-instance] _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.TailSpace.Jets
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators

theorem contDiff_entry {n a : ℕ} (J : compatibleJets n a) (r k : ℕ)
    (hkr : k + r ≤ a) (w : Fin k → Fin n) :
    ContDiff ℝ r (fun X => (entry J k (by omega) w).val.1 X) := by
  induction r generalizing k with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    convert (entry J k (by omega) w).val.1.continuous using 1
    all_goals try with_reducible_and_instances rfl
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

end VelocityDetection.TailSpace.Jets
end

noncomputable section
namespace VelocityDetection.TailSpace.Jets
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators

theorem value_average {n a : ℕ} {k : Coord n → ℝ} (hk : Integrable k)
    (s : ℝ) (J : compatibleJets n a) (X : Coord n) :
    value (average k s J) X = ∫ Y, k Y * value J (X + s • Y) := by
  have hh := (evaluate (a := a) X).integral_comp_comm (integrable_average hk s J)
  simpa only [evaluate_apply, map_smul, translate_value, smul_eq_mul, average] using hh.symm

end VelocityDetection.TailSpace.Jets
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_TailSpaceConvolveRescale
attribute [-instance] _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.TailSpace.Jets
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open HeatKernels

theorem continuous_heat {a : ℕ} (ν : ℝ) (J : compatibleJets 2 a) :
    Continuous (fun t : ℝ => heat ν t J) := by
  exact (continuous_average (integrable_normal 2) J).comp
    (Real.continuous_sqrt.comp (continuous_const.mul continuous_id)).neg

end VelocityDetection.TailSpace.Jets
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_TailSpaceIntegrableCompatible
attribute [-simp] _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.entry_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.TailSpace.Jets.restrictL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_product _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_restrict _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSupportedCurve
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.TailSpace.Jets
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology

theorem value_differentiate {n a : ℕ} (i : Fin n) (J : compatibleJets n (a + 1)) :
    value (differentiate i J) = SpatialCalculus.partialD i (value J) := by
  change (fun X => (entry J 1 (by omega) (Fin.snoc Fin.elim0 i)).val.1 X) = _
  rw [entry_eq_wordPartial]
  simp [wordPartial, show Fin.snoc (α := fun _ => Fin n) Fin.elim0 i 0 = i by
    change Fin.snoc (α := fun _ => Fin n) Fin.elim0 i (Fin.last 0) = i
    exact Fin.snoc_last _ _]

end VelocityDetection.TailSpace.Jets
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_TailSpaceContDiffPartialDInfty
attribute [-instance] _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets
attribute [-simp] _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_restrict
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.TailSpace.Jets
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
open SpatialCalculus

theorem restrict_ofSupportedCurve {a b : ℕ} (hab : a ≤ b) {f : ScalarField 2}
    (hf : ContDiff ℝ ∞ (uncurry f)) (hs : LocalHorizontalSupport f) (t : ℝ) :
    restrict hab (ofSupportedCurve b hf hs t) = ofSupportedCurve a hf hs t := by
  apply value_injective
  rfl

end VelocityDetection.TailSpace.Jets
end

noncomputable section
namespace VelocityDetection.TailSpace.Jets
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology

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

end VelocityDetection.TailSpace.Jets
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
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_MildScalarMild
attribute [-instance] _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets
attribute [-simp] _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.SupportedData.short_curve _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicMild.driftKernel_apply _root_.OAI.VelocityDetection.PeriodicMild.extend_lowerCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_restrict
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.MildScalar
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
open TailSpace.Jets WeakVolterra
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

end VelocityDetection.MildScalar
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_MildScalarSupportedData
attribute [-instance] _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets
attribute [-simp] _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicMild.driftKernel_apply _root_.OAI.VelocityDetection.PeriodicMild.extend_lowerCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_restrict
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.MildScalar.SupportedData
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
open TailSpace.Jets WeakVolterra

@[simp] theorem restrict_jets (d : SupportedData) {a b : ℕ} (hab : a ≤ b) (t : ℝ) :
    restrict hab (d.jets b t) = d.jets a t :=
  restrict_ofSupportedCurve hab d.smooth d.support t

@[simp] theorem lower_curve (d : SupportedData) (T : ℝ) {a b : ℕ} (hab : a ≤ b) :
    lowerCurve hab (d.curve T b) = d.curve T a := by
  apply ContinuousMap.ext
  intro t
  exact d.restrict_jets hab t.val

end VelocityDetection.MildScalar.SupportedData
end

noncomputable section
namespace VelocityDetection.MildScalar
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
open TailSpace.Jets WeakVolterra
variable {ν : ℝ} (hν : 0 < ν) (W : Fin 2 → SupportedData) (g : SupportedData)

@[simp] theorem lower_finiteSolution {T : ℝ} (hT : 0 ≤ T) {a b : ℕ} (hab : a ≤ b) :
    lowerCurve hab (finiteSolution hν W g hT b) = finiteSolution hν W g hT a := by
  simp only [finiteSolution, lower_evolution, SupportedData.lower_curve]

@[simp] theorem short_finiteSolution {S T : ℝ} (hS : 0 ≤ S) (hT : 0 ≤ T)
    (hST : S ≤ T) (a : ℕ) :
    shortCurve hST (finiteSolution hν W g hT a) = finiteSolution hν W g hS a := by
  have hh := short_evolution hS hT hST hν (fun i => (W i).curve T a) (g.curve T a)
  simpa only [finiteSolution, SupportedData.short_curve] using hh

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

end VelocityDetection.MildScalar
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_TailSpaceNormValueLe
attribute [-instance] _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets
attribute [-simp] _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.SupportedData.restrict_jets _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.restrict_driftKernel _root_.OAI.VelocityDetection.MildScalar.restrict_globalJets _root_.OAI.VelocityDetection.MildScalar.restrict_sourceCurve _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_restrict
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.TailSpace.Jets
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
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

end VelocityDetection.TailSpace.Jets
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_TailSpaceIntegrableKernelValue
attribute [-instance] _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets
attribute [-simp] _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.SupportedData.restrict_jets _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.restrict_driftKernel _root_.OAI.VelocityDetection.MildScalar.restrict_globalJets _root_.OAI.VelocityDetection.MildScalar.restrict_sourceCurve _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_restrict
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.TailSpace.Jets
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
open SpatialCalculus HeatKernels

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

end VelocityDetection.TailSpace.Jets
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_TailSpaceRestrictRestrict
attribute [-instance] _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets
attribute [-simp] _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.SupportedData.restrict_jets _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.restrict_driftKernel _root_.OAI.VelocityDetection.MildScalar.restrict_globalJets _root_.OAI.VelocityDetection.MildScalar.restrict_sourceCurve _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.TailSpace.Jets
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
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
  integrable_sum_normed (fun i =>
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
    (integrable_sum_normed (fun i : Fin 2 => (integrable_momentKernel i).norm)).mul_const ‖J‖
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

end VelocityDetection.TailSpace.Jets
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
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_TailSpaceHeatExtension
attribute [-instance] _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets
attribute [-simp] _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.SupportedData.restrict_jets _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.restrict_driftKernel _root_.OAI.VelocityDetection.MildScalar.restrict_globalJets _root_.OAI.VelocityDetection.MildScalar.restrict_sourceCurve _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.TailSpace.Jets
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology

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

end VelocityDetection.TailSpace.Jets
end

noncomputable section
namespace VelocityDetection.TailSpace.Jets
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology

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

end VelocityDetection.TailSpace.Jets
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_TailSpaceContinuousProduct
attribute [-instance] _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.TailSpace.Jets
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology

theorem continuous_product {n a : ℕ} :
    Continuous (fun p : compatibleJets n a × compatibleJets n a => product p.1 p.2) := by
  have hc : Continuous (fun p : compatibleJets n a × compatibleJets n a => productL n a p.1) :=
    (productL n a).continuous.comp continuous_fst
  exact hc.clm_apply continuous_snd

end VelocityDetection.TailSpace.Jets
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_MildScalarGlobalJetsClamp
attribute [-instance] _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets
attribute [-simp] _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.MildScalar
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
open TailSpace.Jets WeakVolterra
variable {ν : ℝ} (hν : 0 < ν) (W : Fin 2 → SupportedData) (g : SupportedData)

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
  simp only [restrictL_apply, SupportedData.restrict_jets, restrict_differentiate,
    restrict_product, restrict_globalJets, pdeSource]

private theorem drift_global {T : ℝ} (hT : 0 ≤ T) {r s : ℝ}
    (hr : r ∈ Icc 0 T) (hs : 0 < s) (a : ℕ) :
    driftKernel hT (ν := ν) (fun i => (W i).curve T a) s r
      (extend hT (finiteSolution hν W g hT a) r) =
      -∑ i : Fin 2, heat ν s (differentiate i
        (product ((W i).jets (a+1) r) (globalJets hν W g (a+1) r))) := by
  simp only [driftKernel_apply, extend_of_mem hT _ hr, SupportedData.curve_apply]
  rw [← globalJets_eq_finite hν W g hT hr a]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hh := heatGradient_restrict hν hs i
    (product ((W i).jets (a+1) r) (globalJets hν W g (a+1) r))
  simpa only [restrict_product, SupportedData.restrict_jets, restrict_globalJets] using hh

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
  rw [extend_of_mem ht (g.curve t a) hr, SupportedData.curve_apply,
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

end VelocityDetection.MildScalar
end

noncomputable section
namespace VelocityDetection.MildScalar
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
open TailSpace.Jets WeakVolterra
variable {ν : ℝ} (hν : 0 < ν) (W : Fin 2 → SupportedData) (g : SupportedData)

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

theorem hasDerivWithinAt_globalJets_oai (a : ℕ) {t : ℝ} (ht : 0 ≤ t) :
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

end VelocityDetection.MildScalar
end

end OAI
end

theorem solution : type_of% @OAI.VelocityDetection.MildScalar.hasDerivWithinAt_globalJets_oai := @OAI.VelocityDetection.MildScalar.hasDerivWithinAt_globalJets_oai
