-- Prove2me | Definitions.hex_c7.hex_42.Def_OAIQ539Nsv002
-- name    : OAIQ539Nsv002
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-01T09:43:39.732301+00:00
-- url     : https://prove2.me/theorems/c742bd86-1cc5-5e5b-ae6d-862d86e9ae15
-- title:
--   Definitions bundle OAIQ539Nsv002 of the split of OpenAI, Velocity-Field Detection of Computation in Forced Navier-Stokes Flows
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.VelocityDetection.main_result`, carved from OpenAI's openai/math development (OpenAI, *Velocity-Field Detection of Computation in Forced Navier-Stokes Flows*, OpenAI Math Release, September 27, 2026, result family 376, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 234 declarations of OpenAI's Lean: 98 definitions, 4 inductive types or structures and 132 theorems. The definitions and types are `OAI.VelocityDetection.BurstTotal.barrierSum`, `OAI.VelocityDetection.BurstTotal.driftData`, `OAI.VelocityDetection.BurstTotal.field`, `OAI.VelocityDetection.BurstTotal.fieldFamily`, `OAI.VelocityDetection.BurstTotal.force`, `OAI.VelocityDetection.BurstTotal.referenceSum`, `OAI.VelocityDetection.BurstTotal.scalar`, `OAI.VelocityDetection.BurstTotal.source`, `OAI.VelocityDetection.BurstTotal.sourceData`, `OAI.VelocityDetection.BurstTotal.sourceFamily`, `OAI.VelocityDetection.BurstTotal.velocity`, `OAI.VelocityDetection.Cutoff.cutoff`, `OAI.VelocityDetection.Cutoff.profile`, `OAI.VelocityDetection.Cutoff.profileD`, `OAI.VelocityDetection.Cutoff.profileDD`, `OAI.VelocityDetection.Cutoff.stepD`, `OAI.VelocityDetection.Cutoff.stepDD`, `OAI.VelocityDetection.Cylinder.EnergyRegularOn`, `OAI.VelocityDetection.Cylinder.energy`, `OAI.VelocityDetection.Cylinder.liftL2`, `OAI.VelocityDetection.Cylinder.navierStokes`, `OAI.VelocityDetection.Cylinder.solvesOn`, `OAI.VelocityDetection.Cylinder.tailsToL2`, `OAI.VelocityDetection.Cylinder.work`, `OAI.VelocityDetection.Effective.MachineRecipe.analyticField`, `OAI.VelocityDetection.Effective.MachineRecipe.analyticForce`, `OAI.VelocityDetection.Effective.direction`, `OAI.VelocityDetection.Effective.point`, `OAI.VelocityDetection.Effective.pull`, `OAI.VelocityDetection.HistoryRouting.data`, `OAI.VelocityDetection.HistoryRouting.initialPoint`, `OAI.VelocityDetection.HistoryRouting.trace`, `OAI.VelocityDetection.MachineCylinder.data`, `OAI.VelocityDetection.MachineCylinder.force`, `OAI.VelocityDetection.MachineCylinder.initialPoint`, `OAI.VelocityDetection.MachineCylinder.velocity`, `OAI.VelocityDetection.MachineTorus.correctnessTrace`, `OAI.VelocityDetection.MachineTorus.data`, `OAI.VelocityDetection.MachineTorus.force`, `OAI.VelocityDetection.MachineTorus.velocity` and 62 more.
--
--   **Sources.** They come from these modules of lean/OAI/MathematicalPhysics, in whole or in part: `NavierStokes_VelocityDetection_BurstTotal`, `NavierStokes_VelocityDetection_BurstTotalForce`, `NavierStokes_VelocityDetection_BurstTotalReferenceSum`, `NavierStokes_VelocityDetection_ChartExpressions`, `NavierStokes_VelocityDetection_Cutoff`, `NavierStokes_VelocityDetection_Cylinder`, `NavierStokes_VelocityDetection_CylinderEnergy`, `NavierStokes_VelocityDetection_CylinderMeasure`, `NavierStokes_VelocityDetection_ExpressionAlgebra`, `NavierStokes_VelocityDetection_ForceExpressions`, `NavierStokes_VelocityDetection_HeatKernelsContDiffKernel`, `NavierStokes_VelocityDetection_HistoryRouting`, `NavierStokes_VelocityDetection_HistoryRoutingTrace`, `NavierStokes_VelocityDetection_MachineCylinder`, `NavierStokes_VelocityDetection_MachineTorus`, `NavierStokes_VelocityDetection_MildScalar`, `NavierStokes_VelocityDetection_MildScalarContDiffScalar`, `NavierStokes_VelocityDetection_MildScalarGlobalJetsClamp`, `NavierStokes_VelocityDetection_MildScalarMild`, `NavierStokes_VelocityDetection_MildScalarSupportedData`, `NavierStokes_VelocityDetection_MildScalarTimeDerivative`, `NavierStokes_VelocityDetection_Model`, `NavierStokes_VelocityDetection_MovingCutoff`, `NavierStokes_VelocityDetection_ParabolicComparison`, `NavierStokes_VelocityDetection_PeriodicComparison`, `NavierStokes_VelocityDetection_PeriodicHeat`, `NavierStokes_VelocityDetection_PeriodicJets`, `NavierStokes_VelocityDetection_PeriodicJetsCalculus`, `NavierStokes_VelocityDetection_PeriodicMild`, `NavierStokes_VelocityDetection_PeriodicMildGlobalJetsClamp`, `NavierStokes_VelocityDetection_PeriodicMildMild`, `NavierStokes_VelocityDetection_PeriodicMildPeriodicData`, `NavierStokes_VelocityDetection_PeriodicMildTimeDerivative`, `NavierStokes_VelocityDetection_PeriodicSpaceOfPeriodicCurve`, `NavierStokes_VelocityDetection_PeriodicSpaceRestrictRestrict`, `NavierStokes_VelocityDetection_RoutingArrayTrace`, `NavierStokes_VelocityDetection_RoutingSupport`, `NavierStokes_VelocityDetection_TailConvolution`, `NavierStokes_VelocityDetection_TailDifferentiability`, `NavierStokes_VelocityDetection_TailSpace`, `NavierStokes_VelocityDetection_TailSpaceContinuousAverageJoint`, `NavierStokes_VelocityDetection_TailSpaceConvolveRescale`, `NavierStokes_VelocityDetection_TailSpaceHeatDerivative`, `NavierStokes_VelocityDetection_TailSpaceHeatExtension`, `NavierStokes_VelocityDetection_TailSpaceIntegrableCompatible`, `NavierStokes_VelocityDetection_TailSpaceNormValueLe`, `NavierStokes_VelocityDetection_TorusClass`, `NavierStokes_VelocityDetection_TorusClassContinuousOnEnergy`, `NavierStokes_VelocityDetection_TranslationGates`, `NavierStokes_VelocityDetection_WeakVolterra`.
--
--   **Imports.** It imports the published bundles `Def_NavierStokesVelocity` and `Def_VelocityDetectionPrograms`; the bundles `OAIQ539Nsv000` and `OAIQ539Nsv001` of this split.
--
--   **Imported by** (directly, in this split): the statements `OAI.VelocityDetection.MachineCylinder.analytic_result`, `OAI.VelocityDetection.MachineCylinder.unique`, `OAI.VelocityDetection.MachineTorus.analytic_result` and `OAI.VelocityDetection.MildScalar.hasDerivWithinAt_globalJets`; the proofs of `OAI.VelocityDetection.MachineCylinder.analytic_result`, `OAI.VelocityDetection.MachineCylinder.unique`, `OAI.VelocityDetection.MachineTorus.analytic_result`, `OAI.VelocityDetection.MildScalar.hasDerivWithinAt_globalJets` and `OAI.VelocityDetection.main_result`.
-- source:
--   OpenAI, Velocity-Field Detection of Computation in Forced Navier-Stokes Flows, OpenAI Math Release, September 27, 2026, https://github.com/openai/math (result family 376; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Velocity-Field-Detection-of-Computation-in-Forced-Navier-Stokes-Flows-September-27-2026/manuscript.pdf; Apache License 2.0); definitions carved from lean/OAI/MathematicalPhysics at commit 3344da5

import Mathlib
import Definitions.hex_94.hex_e7.Def_NavierStokesVelocity
import Definitions.hex_a6.hex_bc.Def_VelocityDetectionPrograms
import Definitions.hex_f6.hex_67.Def_OAIQ539Nsv000
import Definitions.hex_19.hex_3d.Def_OAIQ539Nsv001

section
-- module Solutions.OAIQ539NSV.Compat
namespace OAI

/-! Compatibility with the newer Lean core OpenAI's code was written against: lemmas it uses by
names this environment (Lean 4.33.1, Mathlib 0df444a) does not have yet. Each is the
corresponding `if_pos` / `if_neg` / `dif_pos` / `dif_neg`. The `dite` forms are stated as
`dite p a b`, not with the `if hp : p then …` notation: its eta-expanded lambdas form is a higher-order pattern
that `rw` cannot find (DepthThree, PeriodicTiling 2026-10-25). -/
section OAICompat434
/-- `norm_num` cannot decide equalities of `Fin` literals here (oaiq-091). -/
@[simp] theorem fin3_lit_0_1 : ((0 : Fin 3) = 1) ↔ False := by decide
@[simp] theorem fin3_lit_1_0 : ((1 : Fin 3) = 0) ↔ False := by decide
@[simp] theorem fin3_lit_2_0 : ((2 : Fin 3) = 0) ↔ False := by decide
@[simp] theorem fin3_lit_2_1 : ((2 : Fin 3) = 1) ↔ False := by decide
@[simp] theorem fin4_lit_0_1 : ((0 : Fin 4) = 1) ↔ False := by decide
@[simp] theorem fin4_lit_0_2 : ((0 : Fin 4) = 2) ↔ False := by decide
@[simp] theorem fin4_lit_0_3 : ((0 : Fin 4) = 3) ↔ False := by decide
@[simp] theorem fin4_lit_1_0 : ((1 : Fin 4) = 0) ↔ False := by decide
@[simp] theorem fin4_lit_1_2 : ((1 : Fin 4) = 2) ↔ False := by decide
@[simp] theorem fin4_lit_1_3 : ((1 : Fin 4) = 3) ↔ False := by decide
@[simp] theorem fin4_lit_2_0 : ((2 : Fin 4) = 0) ↔ False := by decide
@[simp] theorem fin4_lit_2_1 : ((2 : Fin 4) = 1) ↔ False := by decide
@[simp] theorem fin4_lit_2_3 : ((2 : Fin 4) = 3) ↔ False := by decide
@[simp] theorem fin4_lit_3_0 : ((3 : Fin 4) = 0) ↔ False := by decide
@[simp] theorem fin4_lit_3_1 : ((3 : Fin 4) = 1) ↔ False := by decide
@[simp] theorem fin4_lit_3_2 : ((3 : Fin 4) = 2) ↔ False := by decide
@[simp] theorem fin5_lit_0_1 : ((0 : Fin 5) = 1) ↔ False := by decide
@[simp] theorem fin5_lit_0_2 : ((0 : Fin 5) = 2) ↔ False := by decide
@[simp] theorem fin5_lit_0_3 : ((0 : Fin 5) = 3) ↔ False := by decide
@[simp] theorem fin5_lit_0_4 : ((0 : Fin 5) = 4) ↔ False := by decide
@[simp] theorem fin5_lit_1_0 : ((1 : Fin 5) = 0) ↔ False := by decide
@[simp] theorem fin5_lit_1_2 : ((1 : Fin 5) = 2) ↔ False := by decide
@[simp] theorem fin5_lit_1_3 : ((1 : Fin 5) = 3) ↔ False := by decide
@[simp] theorem fin5_lit_1_4 : ((1 : Fin 5) = 4) ↔ False := by decide
@[simp] theorem fin5_lit_2_0 : ((2 : Fin 5) = 0) ↔ False := by decide
@[simp] theorem fin5_lit_2_1 : ((2 : Fin 5) = 1) ↔ False := by decide
@[simp] theorem fin5_lit_2_3 : ((2 : Fin 5) = 3) ↔ False := by decide
@[simp] theorem fin5_lit_2_4 : ((2 : Fin 5) = 4) ↔ False := by decide
@[simp] theorem fin5_lit_3_0 : ((3 : Fin 5) = 0) ↔ False := by decide
@[simp] theorem fin5_lit_3_1 : ((3 : Fin 5) = 1) ↔ False := by decide
@[simp] theorem fin5_lit_3_2 : ((3 : Fin 5) = 2) ↔ False := by decide
@[simp] theorem fin5_lit_3_4 : ((3 : Fin 5) = 4) ↔ False := by decide
@[simp] theorem fin5_lit_4_0 : ((4 : Fin 5) = 0) ↔ False := by decide
@[simp] theorem fin5_lit_4_1 : ((4 : Fin 5) = 1) ↔ False := by decide
@[simp] theorem fin5_lit_4_2 : ((4 : Fin 5) = 2) ↔ False := by decide
@[simp] theorem fin5_lit_4_3 : ((4 : Fin 5) = 3) ↔ False := by decide
end OAICompat434

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_Model
attribute [-instance] _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets _root_.OAI.VelocityDetection.TailSpace.instCompleteSpaceSubtypeProdZeroAtInftyContinuousMapCoordRealAEEqFunVolumeMemAddSubgroupLpOfNatENNRealSubmoduleCompatible
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection
open scoped BigOperators Topology ContDiff
open Set Function Filter

def horizontalResidual (ν : ℝ) (a : VectorField 2) : VectorField 2 :=
  fun t x i => timeD (fun s y => a s y i) t x +
    advection a (fun s y => a s y i) t x -
    ν * laplacian (fun s y => a s y i) t x

def triangularForce (ν : ℝ) (a : VectorField 2) (h : ScalarField 2) : VectorField 3 :=
  liftVelocity (horizontalResidual ν a) h

end VelocityDetection
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_TranslationGates
attribute [-instance] _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets _root_.OAI.VelocityDetection.TailSpace.instCompleteSpaceSubtypeProdZeroAtInftyContinuousMapCoordRealAEEqFunVolumeMemAddSubgroupLpOfNatENNRealSubmoduleCompatible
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

def array {ι : Type*} (s : Finset ι) (R : ℝ) (c G : ι → Coord 2)
    (X : Coord 2) : Coord 2 := ∑ k ∈ s, field R (c k) (G k) X

end VelocityDetection.TranslationGates
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_Cylinder
attribute [-instance] _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets _root_.OAI.VelocityDetection.TailSpace.instCompleteSpaceSubtypeProdZeroAtInftyContinuousMapCoordRealAEEqFunVolumeMemAddSubgroupLpOfNatENNRealSubmoduleCompatible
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

abbrev energy (e : Space → Vect) : ℝ := ∫ x, ∑ i, (e x i)^2 ∂measure

abbrev work (e g : Space → Vect) : ℝ := ∫ x, ∑ i, e x i * g x i ∂measure

end VelocityDetection.Cylinder
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_CylinderEnergy
attribute [-instance] _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets _root_.OAI.VelocityDetection.TailSpace.instCompleteSpaceSubtypeProdZeroAtInftyContinuousMapCoordRealAEEqFunVolumeMemAddSubgroupLpOfNatENNRealSubmoduleCompatible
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

structure EnergyRegularOn (u du : ℝ → Space → Vect) (p : ℝ → Space → ℝ)
    (T : ℝ) : Prop where
  space : ∀ t ∈ Icc 0 T, SliceH2 (u t)
  pressure : ∀ t ∈ Icc 0 T, PressureH1 (p t)
  pointwise_time : ∀ t ∈ Icc 0 T, ∀ x i,
    HasDerivWithinAt (fun s => u s x i) (du t x i) (Icc 0 T) t
  strong_time : ∃ E dE : ℝ → Fin 3 → L2Space,
    (∀ i, ContinuousOn (fun t => E t i) (Icc 0 T)) ∧
    (∀ t ∈ Icc 0 T, ∀ i, (fun x => E t i x) =ᵐ[measure] (fun x => u t x i)) ∧
    (∀ t ∈ Icc 0 T, ∀ i, (fun x => dE t i x) =ᵐ[measure] (fun x => du t x i)) ∧
    (∀ t ∈ Icc 0 T, ∀ i,
      HasDerivWithinAt (fun t => E t i) (dE t i) (Icc 0 T) t)
  bounded : ∃ B : ℝ, 0 ≤ B ∧
    (∀ t ∈ Icc 0 T, ∀ x i, |u t x i| ≤ B) ∧
    (∀ t ∈ Icc 0 T, ∀ x i k, |D k (fun y => u t y i) x| ≤ B)

def solvesOn (ν : ℝ) (f u du : ℝ → Space → Vect) (p : ℝ → Space → ℝ)
    (T : ℝ) : Prop :=
  (∀ t ∈ Icc 0 T, ∀ x, div (u t) x = 0) ∧
  (∀ t ∈ Icc 0 T, ∀ x i,
    du t x i + (∑ k, u t x k * D k (fun y => u t y i) x) =
      -D i (p t) x + ν * lap (fun y => u t y i) x + f t x i)

def navierStokes (ν : ℝ) (f u : ℝ → Space → Vect) (p : ℝ → Space → ℝ) : Prop :=
  (∀ t ≥ 0, ∀ x, div (u t) x = 0) ∧
  (∀ t ≥ 0, ∀ x i,
    dt u t x i + (∑ k, u t x k * D k (fun y => u t y i) x) =
     -D i (p t) x + ν * lap (fun y => u t y i) x + f t x i) ∧
  (∀ x, u 0 x = 0)

end VelocityDetection.Cylinder
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_TailSpace
attribute [-instance] _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets _root_.OAI.VelocityDetection.TailSpace.instCompleteSpaceSubtypeProdZeroAtInftyContinuousMapCoordRealAEEqFunVolumeMemAddSubgroupLpOfNatENNRealSubmoduleCompatible
attribute [-simp] _root_.OAI.VelocityDetection.Cylinder.join_split _root_.OAI.VelocityDetection.HeatKernels.integral_kernel _root_.OAI.VelocityDetection.HeatKernels.integral_normal _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.entry_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.TailSpace.Jets.glue_value _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_add _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.heat_zero _root_.OAI.VelocityDetection.TailSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.TailSpace.Jets.norm_translate _root_.OAI.VelocityDetection.TailSpace.Jets.productL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrictL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_entry _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_product _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_restrict _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_add _root_.OAI.VelocityDetection.TailSpace.Jets.translate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.translate_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_zero _root_.OAI.VelocityDetection.TailSpace.Jets.value_add _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSupportedCurve _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.TailSpace.Jets.value_product _root_.OAI.VelocityDetection.TailSpace.Jets.value_smul _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.TailSpace.eval_apply _root_.OAI.VelocityDetection.TailSpace.mul_apply _root_.OAI.VelocityDetection.TailSpace.norm_translate _root_.OAI.VelocityDetection.TailSpace.ofCompact_apply _root_.OAI.VelocityDetection.TailSpace.toC0_apply _root_.OAI.VelocityDetection.TailSpace.toL1_apply _root_.OAI.VelocityDetection.TailSpace.translate_add _root_.OAI.VelocityDetection.TailSpace.translate_apply _root_.OAI.VelocityDetection.TailSpace.translate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.TailSpace
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty

theorem memLp_two {n : ℕ} (f : C₀(Coord n, ℝ)) (hfi : Integrable (fun X => f X)) :
    MemLp (fun X => f X) 2 volume := by
  apply (memLp_two_iff_integrable_sq hfi.aestronglyMeasurable).mpr
  apply (hfi.norm.const_mul ‖f‖).mono' ?_ ?_
  · exact hfi.aestronglyMeasurable.pow 2
  · filter_upwards [] with X
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hbound : ‖f X‖ ≤ ‖f‖ := BoundedContinuousFunction.norm_coe_le_norm f.toBCF X
    calc
      (f X) ^ 2 = ‖f X‖ * ‖f X‖ := by simp [Real.norm_eq_abs, ← sq, sq_abs]
      _ ≤ ‖f‖ * ‖f X‖ := mul_le_mul_of_nonneg_right hbound (norm_nonneg _)

theorem integral_sq_le {n : ℕ} (f : C₀(Coord n, ℝ))
    (hfi : Integrable (fun X => f X)) :
    (∫ X, (f X) ^ 2) ≤ ‖f‖ * (∫ X, ‖f X‖) := by
  rw [← integral_const_mul]
  apply integral_mono
    ((memLp_two_iff_integrable_sq hfi.aestronglyMeasurable).mp (memLp_two f hfi))
    (hfi.norm.const_mul _) (fun X => ?_)
  have hbound : ‖f X‖ ≤ ‖f‖ := BoundedContinuousFunction.norm_coe_le_norm f.toBCF X
  calc
    (f X) ^ 2 = ‖f X‖ * ‖f X‖ := by simp [Real.norm_eq_abs, ← sq, sq_abs]
    _ ≤ ‖f‖ * ‖f X‖ := mul_le_mul_of_nonneg_right hbound (norm_nonneg _)

theorem L2_norm_sq {n : ℕ} {f : Coord n → ℝ}
    (hf : MemLp f 2 volume) : ‖hf.toLp f‖ ^ 2 = ∫ X, (f X) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with X hX
  simp [hX, Real.norm_eq_abs, sq_abs]

theorem member_memLp {n : ℕ} (v : compatible n) :
    MemLp (fun X => v.val.1 X) 2 volume :=
  memLp_two v.val.1 ((L1.integrable_coeFn v.val.2).congr v.property)

def toL2Linear (n : ℕ) : compatible n →ₗ[ℝ] Lp ℝ 2 (volume : Measure (Coord n)) where
  toFun v := (member_memLp v).toLp (fun X => v.val.1 X)
  map_add' v w := by
    apply Lp.ext
    filter_upwards [(member_memLp (v + w)).coeFn_toLp,
      Lp.coeFn_add ((member_memLp v).toLp _) ((member_memLp w).toLp _),
      (member_memLp v).coeFn_toLp, (member_memLp w).coeFn_toLp] with X hvw ha hv hw
    rw [hvw, ha]
    simp only [Pi.add_apply, hv, hw]
    rfl
  map_smul' c v := by
    apply Lp.ext
    filter_upwards [(member_memLp (c • v)).coeFn_toLp,
      Lp.coeFn_smul c ((member_memLp v).toLp _),
      (member_memLp v).coeFn_toLp] with X hcv hs hv
    change _ = (c • (member_memLp v).toLp _) X
    rw [hcv, hs]
    simp only [Pi.smul_apply, hv]
    rfl

theorem norm_toL2Linear_sq_le {n : ℕ} (v : compatible n) :
    ‖toL2Linear n v‖ ^ 2 ≤ ‖v.val.1‖ * ‖v.val.2‖ := by
  change ‖(member_memLp v).toLp (fun X => v.val.1 X)‖ ^ 2 ≤ _
  rw [L2_norm_sq, L1.norm_eq_integral_norm]
  have hv : (fun X => v.val.2 X) =ᵐ[volume] (fun X => v.val.1 X) := v.property
  have heq : (∫ X, ‖v.val.2 X‖) = ∫ X, ‖v.val.1 X‖ := integral_congr_ae (hv.fun_comp norm)
  rw [heq]
  exact integral_sq_le v.val.1 ((L1.integrable_coeFn v.val.2).congr v.property)

theorem norm_toL2Linear_le {n : ℕ} (v : compatible n) :
    ‖toL2Linear n v‖ ≤ ‖v‖ := by
  have h := norm_toL2Linear_sq_le v
  have h1 : ‖v.val.1‖ ≤ ‖v‖ := norm_fst_le v.val
  have h2 : ‖v.val.2‖ ≤ ‖v‖ := norm_snd_le v.val
  have hh := mul_le_mul h1 h2 (norm_nonneg v.val.2) (norm_nonneg v)
  nlinarith [norm_nonneg v, norm_nonneg (toL2Linear n v)]

def toL2 (n : ℕ) : compatible n →L[ℝ] Lp ℝ 2 (volume : Measure (Coord n)) where
  toLinearMap := toL2Linear n
  cont := AddMonoidHomClass.continuous_of_bound (toL2Linear n) 1 (fun v => by
    simpa only [one_mul] using norm_toL2Linear_le (n := n) v)

end VelocityDetection.TailSpace
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_CylinderMeasure
attribute [-instance] _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets _root_.OAI.VelocityDetection.TailSpace.instCompleteSpaceSubtypeProdZeroAtInftyContinuousMapCoordRealAEEqFunVolumeMemAddSubgroupLpOfNatENNRealSubmoduleCompatible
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

theorem measurePreserving_horizontal :
    MeasurePreserving (Prod.fst : Space → Coord 2) measure volume := by
  let := probability_vertical
  exact measurePreserving_fst

def liftL2 : Lp ℝ 2 (volume : Measure (Coord 2)) →L[ℝ] L2Space :=
  (Lp.compMeasurePreservingₗᵢ ℝ Prod.fst measurePreserving_horizontal).toContinuousLinearMap

def tailsToL2 : TailSpace.compatible 2 →L[ℝ] L2Space :=
  liftL2.comp (TailSpace.toL2 2)

end VelocityDetection.Cylinder
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_TailDifferentiability
attribute [-instance] _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets _root_.OAI.VelocityDetection.TailSpace.instCompleteSpaceSubtypeProdZeroAtInftyContinuousMapCoordRealAEEqFunVolumeMemAddSubgroupLpOfNatENNRealSubmoduleCompatible
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.TailSpace
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty

def ContinuousTails (f : ScalarField 2) : Prop :=
  ∃ F : ℝ → compatible 2, ContinuousOn F (Ici 0) ∧
    ∀ t X, (F t).val.1 X = f t X

def C1Tails (f : ScalarField 2) : Prop :=
  ∃ F dF : ℝ → compatible 2,
    ContinuousOn F (Ici 0) ∧ ContinuousOn dF (Ici 0) ∧
    (∀ t X, (F t).val.1 X = f t X) ∧
    (∀ t ≥ 0, HasDerivWithinAt F (dF t) (Ici 0) t)

end VelocityDetection.TailSpace
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_HistoryRouting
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
open Expanding Stacks
variable {N b : ℕ} (hN : 0 < N) (hb : 0 < b)
  (table : Fin N → Fin b → Option (Rule (Fin N) b))

theorem count_eq (m n : ℕ) :
    count (K N b m) (D N b) n =
      ((N * History.radix N b ^ n) * capacity b (m + 1) n ^ 2 : ℕ) := by
  simpa only [count, D, K, Nat.cast_mul, Nat.cast_pow] using
    (congrArg (fun k : ℕ => (k : ℝ)) (History.address_count_geometric (N := N) (b := b) (m + 1) n)).symm

def data (m : ℕ) : RoutingData where
  K := K N b m
  D := D N b
  K_nonneg := K_nonneg N b m
  D_ge_one := D_ge_one hN hb
  Instruction n := History.Active hb table (capacity b (m + 1) n) (History.radix N b ^ n)
  finite _ := inferInstance
  source _ := History.sourceAddress hb table
  target _ := History.targetAddress hb table
  sign _ c := sign hb table (History.target hb table c)
  source_injective _ := History.sourceAddress_injective hb table (pow_pos hb _)
  target_injective _ := History.targetAddress_injective hb table (pow_pos hb _)
    (capacity_dvd (by omega))
  source_count n c := by
    rw [count_eq]
    exact_mod_cast History.sourceAddress_count hb table c
  target_count n c := by
    rw [count_eq, capacity_succ, pow_succ']
    exact_mod_cast History.targetAddress_count hb table (capacity_dvd (by omega)) c
  abs_sign _ c := abs_sign hb table (History.target hb table c)

end VelocityDetection.HistoryRouting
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

theorem integral_norm_partialD_kernel {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) (i : Fin 2) :
    (∫ Y, ‖partialD i (kernel ν t) Y‖) =
      (Real.sqrt (2 * ν * t))⁻¹ * absoluteMoment i := by
  rw [partialD_kernel_rescale hν ht]
  simp only [norm_mul, norm_neg, norm_inv,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [integral_const_mul]
  congr 1
  have hr : 0 < Real.sqrt (2 * ν * t) := Real.sqrt_pos.mpr (by positivity)
  have he : (fun Y => |rescale (momentKernel i) (Real.sqrt (2 * ν * t)) Y|) =
      rescale (fun Y => ‖momentKernel i Y‖) (Real.sqrt (2 * ν * t)) := by
    funext Y
    simp only [rescale, abs_mul, abs_inv, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg (Real.sqrt (2 * ν * t)))]
  rw [he, integral_rescale _ hr]
  rfl

theorem integral_norm_partialD_kernel_eq {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) (i : Fin 2) :
    (∫ Y, ‖partialD i (kernel ν t) Y‖) =
      (absoluteMoment i / Real.sqrt (2 * ν)) * (Real.sqrt t)⁻¹ := by
  rw [integral_norm_partialD_kernel hν ht, Real.sqrt_mul (by positivity), mul_inv_rev]
  ring

end VelocityDetection.HeatKernels
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_TailConvolution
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

def convolve {n a : ℕ} {k : Coord n → ℝ} (hk : Integrable k) :
    compatibleJets n a →L[ℝ] compatibleJets n a := averageL hk (-1)

theorem norm_convolve_le {n a : ℕ} {k : Coord n → ℝ} (hk : Integrable k)
    (J : compatibleJets n a) : ‖convolve hk J‖ ≤ (∫ Y, ‖k Y‖) * ‖J‖ :=
  norm_average_le hk (-1) J

theorem continuous_average {n a : ℕ} {k : Coord n → ℝ} (hk : Integrable k)
    (J : compatibleJets n a) : Continuous (fun s : ℝ => average k s J) := by
  apply continuous_of_dominated (bound := fun Y => ‖k Y‖ * ‖J‖)
  · intro s
    exact (integrable_average hk s J).aestronglyMeasurable
  · intro s
    filter_upwards [] with Y
    simp only [norm_smul, norm_translate, le_refl]
  · exact hk.norm.mul_const ‖J‖
  · filter_upwards [] with Y
    have hs : Continuous (fun s : ℝ => s • Y) := continuous_id.smul continuous_const
    have ht : Continuous (fun s : ℝ => translate (s • Y) J) :=
      (continuous_translate J).comp hs
    exact ht.const_smul (k Y)

theorem norm_average_le_of_probability_kernel {n a : ℕ} {k : Coord n → ℝ}
    (hk : Integrable k) (hn : ∀ Y, 0 ≤ k Y) (hm : ∫ Y, k Y = 1)
    (s : ℝ) (J : compatibleJets n a) : ‖average k s J‖ ≤ ‖J‖ := by
  have he : (∫ Y, ‖k Y‖) = 1 := by simpa only [Real.norm_eq_abs, abs_of_nonneg (hn _)] using hm
  simpa only [he, one_mul] using norm_average_le hk s J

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

theorem convolve_rescale {n a : ℕ} {k : Coord n → ℝ} (hk : Integrable k)
    {r : ℝ} (hr : 0 < r) (J : compatibleJets n a) :
    convolve (integrable_rescale hk hr) J = average k (-r) J := by
  have hh := Measure.integral_comp_smul_of_nonneg volume
    (fun X : Coord n => k (r⁻¹ • X) • translate (-X) J) r (hR := hr.le)
  simp only [Coord, Module.finrank_pi, Fintype.card_fin, inv_smul_smul₀ hr.ne',
    ← neg_smul] at hh
  change (∫ X, rescale k r X • translate ((-1 : ℝ) • X) J) = _
  simp only [rescale, neg_one_smul, mul_smul]
  rw [integral_smul]
  exact hh.symm

theorem norm_heat_le {a : ℕ} (ν t : ℝ) (J : compatibleJets 2 a) : ‖heat ν t J‖ ≤ ‖J‖ :=
  norm_average_le_of_probability_kernel (integrable_normal 2) (normal_nonneg 2)
    (integral_normal 2) _ J

end VelocityDetection.TailSpace.Jets
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_TailSpaceHeatDerivative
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
open HeatKernels SpatialCalculus

def heatDerivative {a : ℕ} {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) (i : Fin 2) :
    compatibleJets 2 a →L[ℝ] compatibleJets 2 a :=
  convolve (integrable_partialD_kernel hν ht i)

theorem norm_heatDerivative_le {a : ℕ} {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t)
    (i : Fin 2) (J : compatibleJets 2 a) :
    ‖heatDerivative hν ht i J‖ ≤
      (absoluteMoment i / Real.sqrt (2 * ν)) * (Real.sqrt t)⁻¹ * ‖J‖ := by
  simpa only [heatDerivative, integral_norm_partialD_kernel_eq hν ht i] using
    norm_convolve_le (integrable_partialD_kernel hν ht i) J

end VelocityDetection.TailSpace.Jets
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_TailSpaceContinuousAverageJoint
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
open HeatKernels SpatialCalculus

theorem continuous_average_joint {n a : ℕ} {k : Coord n → ℝ} (hk : Integrable k) :
    Continuous (fun p : ℝ × compatibleJets n a => average k p.1 p.2) := by
  apply continuous_prod_of_continuous_lipschitzWith' _
    ⟨∫ Y, ‖k Y‖, integral_nonneg (fun _ => norm_nonneg _)⟩
  · intro s
    have hh := AddMonoidHomClass.lipschitz_of_bound (averageL (a := a) hk s)
      (∫ Y, ‖k Y‖) (norm_average_le (a := a) hk s)
    rw [Real.toNNReal_of_nonneg (integral_nonneg (fun Y => norm_nonneg (k Y)))] at hh
    exact hh
  · exact continuous_average hk

theorem heatDerivative_eq_average {a : ℕ} {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t)
    (i : Fin 2) (J : compatibleJets 2 a) :
    heatDerivative hν ht i J = -(Real.sqrt (2 * ν * t))⁻¹ •
      average (momentKernel i) (-Real.sqrt (2 * ν * t)) J := by
  have hr : 0 < Real.sqrt (2 * ν * t) := Real.sqrt_pos.mpr (by positivity)
  have hc := convolve_rescale (integrable_momentKernel i) hr J
  change average (SpatialCalculus.partialD i (kernel ν t)) (-1) J = _
  rw [partialD_kernel_rescale hν ht]
  simp only [average, mul_smul]
  rw [integral_smul]
  exact congrArg (fun V => -(Real.sqrt (2 * ν * t))⁻¹ • V) hc

end VelocityDetection.TailSpace.Jets
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_TailSpaceIntegrableCompatible
attribute [-instance] _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets
attribute [-simp] _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.entry_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.TailSpace.Jets.restrictL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_product _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_restrict _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSupportedCurve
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

theorem heatGradient_eq {a : ℕ} {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t)
    (i : Fin 2) (J : compatibleJets 2 a) :
    heatGradient ν t i J = heatDerivative hν ht i J :=
  (heatDerivative_eq_average hν ht i J).symm

theorem norm_heatGradient_le {a : ℕ} {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t)
    (i : Fin 2) (J : compatibleJets 2 a) :
    ‖heatGradient ν t i J‖ ≤
      (absoluteMoment i / Real.sqrt (2 * ν)) * (Real.sqrt t)⁻¹ * ‖J‖ := by
  rw [heatGradient_eq hν ht]
  exact norm_heatDerivative_le hν ht i J

theorem continuous_heat_joint {a : ℕ} (ν : ℝ) :
    Continuous (fun p : ℝ × compatibleJets 2 a => heat ν p.1 p.2) := by
  exact (continuous_average_joint (integrable_normal 2)).comp
    (((Real.continuous_sqrt.comp (continuous_const.mul continuous_fst)).neg).prodMk continuous_snd)

theorem continuousOn_heatGradient_joint {a : ℕ} {ν : ℝ} (hν : 0 < ν) (i : Fin 2) :
    ContinuousOn (fun p : ℝ × compatibleJets 2 a => heatGradient ν p.1 i p.2)
      (Ioi (0 : ℝ) ×ˢ univ) := by
  have hs : Continuous (fun p : ℝ × compatibleJets 2 a => Real.sqrt (2 * ν * p.1)) :=
    Real.continuous_sqrt.comp (continuous_const.mul continuous_fst)
  have hi : ContinuousOn (fun p : ℝ × compatibleJets 2 a => (Real.sqrt (2 * ν * p.1))⁻¹)
      (Ioi (0 : ℝ) ×ˢ univ) := hs.continuousOn.inv₀ (fun p hp =>
        (Real.sqrt_pos.mpr (mul_pos (mul_pos (by norm_num) hν) hp.1)).ne')
  have hc := (continuous_average_joint (a := a) (integrable_momentKernel i)).comp
    (hs.neg.prodMk continuous_snd)
  exact hi.neg.smul hc.continuousOn

end VelocityDetection.TailSpace.Jets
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

def convolve {n a : ℕ} {k : Coord n → ℝ} (hk : Integrable k) :
    compatibleJets n a →L[ℝ] compatibleJets n a := averageL hk (-1)

theorem norm_convolve_le {n a : ℕ} {k : Coord n → ℝ} (hk : Integrable k)
    (J : compatibleJets n a) : ‖convolve hk J‖ ≤ (∫ Y, ‖k Y‖) * ‖J‖ :=
  norm_average_le hk (-1) J

theorem continuous_average {n a : ℕ} {k : Coord n → ℝ} (hk : Integrable k)
    (J : compatibleJets n a) : Continuous (fun s : ℝ => average k s J) := by
  apply continuous_of_dominated (bound := fun Y => ‖k Y‖ * ‖J‖)
  · intro s
    exact (integrable_average hk s J).aestronglyMeasurable
  · intro s
    filter_upwards [] with Y
    simp only [norm_smul, norm_translate, le_refl]
  · exact hk.norm.mul_const ‖J‖
  · filter_upwards [] with Y
    have hs : Continuous (fun s : ℝ => s • Y) := continuous_id.smul continuous_const
    have ht : Continuous (fun s : ℝ => translate (s • Y) J) :=
      (continuous_translate J).comp hs
    exact ht.const_smul (k Y)

theorem norm_average_le_of_probability_kernel {n a : ℕ} {k : Coord n → ℝ}
    (hk : Integrable k) (hn : ∀ Y, 0 ≤ k Y) (hm : ∫ Y, k Y = 1)
    (s : ℝ) (J : compatibleJets n a) : ‖average k s J‖ ≤ ‖J‖ := by
  have he : (∫ Y, ‖k Y‖) = 1 := by simpa only [Real.norm_eq_abs, abs_of_nonneg (hn _)] using hm
  simpa only [he, one_mul] using norm_average_le hk s J

end VelocityDetection.PeriodicSpace.Jets
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_PeriodicJetsCalculus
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
open HeatKernels

theorem convolve_rescale {n a : ℕ} {k : Coord n → ℝ} (hk : Integrable k)
    {r : ℝ} (hr : 0 < r) (J : compatibleJets n a) :
    convolve (integrable_rescale hk hr) J = average k (-r) J := by
  have hh := Measure.integral_comp_smul_of_nonneg volume
    (fun X : Coord n => k (r⁻¹ • X) • translate (-X) J) r (hR := hr.le)
  simp only [Coord, Module.finrank_pi, Fintype.card_fin, inv_smul_smul₀ hr.ne',
    ← neg_smul] at hh
  change (∫ X, rescale k r X • translate ((-1 : ℝ) • X) J) = _
  simp only [rescale, neg_one_smul, mul_smul]
  rw [integral_smul]
  exact hh.symm

theorem norm_heat_le {a : ℕ} (ν t : ℝ) (J : compatibleJets 2 a) : ‖heat ν t J‖ ≤ ‖J‖ :=
  norm_average_le_of_probability_kernel (integrable_normal 2) (normal_nonneg 2)
    (integral_normal 2) _ J

end VelocityDetection.PeriodicSpace.Jets
end

noncomputable section
namespace VelocityDetection.PeriodicSpace.Jets
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open scoped Topology ContDiff ZeroAtInfty BigOperators
open HeatKernels SpatialCalculus

def heatDerivative {a : ℕ} {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) (i : Fin 2) :
    compatibleJets 2 a →L[ℝ] compatibleJets 2 a :=
  convolve (integrable_partialD_kernel hν ht i)

theorem norm_heatDerivative_le {a : ℕ} {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t)
    (i : Fin 2) (J : compatibleJets 2 a) :
    ‖heatDerivative hν ht i J‖ ≤
      (absoluteMoment i / Real.sqrt (2 * ν)) * (Real.sqrt t)⁻¹ * ‖J‖ := by
  simpa only [heatDerivative, integral_norm_partialD_kernel_eq hν ht i] using
    norm_convolve_le (integrable_partialD_kernel hν ht i) J

theorem continuous_average_joint {n a : ℕ} {k : Coord n → ℝ} (hk : Integrable k) :
    Continuous (fun p : ℝ × compatibleJets n a => average k p.1 p.2) := by
  apply continuous_prod_of_continuous_lipschitzWith' _
    ⟨∫ Y, ‖k Y‖, integral_nonneg (fun _ => norm_nonneg _)⟩
  · intro s
    have hh := AddMonoidHomClass.lipschitz_of_bound (averageL (a := a) hk s)
      (∫ Y, ‖k Y‖) (norm_average_le (a := a) hk s)
    rw [Real.toNNReal_of_nonneg (integral_nonneg (fun Y => norm_nonneg (k Y)))] at hh
    exact hh
  · exact continuous_average hk

theorem heatDerivative_eq_average {a : ℕ} {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t)
    (i : Fin 2) (J : compatibleJets 2 a) :
    heatDerivative hν ht i J = -(Real.sqrt (2 * ν * t))⁻¹ •
      average (momentKernel i) (-Real.sqrt (2 * ν * t)) J := by
  have hr : 0 < Real.sqrt (2 * ν * t) := Real.sqrt_pos.mpr (by positivity)
  have hc := convolve_rescale (integrable_momentKernel i) hr J
  change average (SpatialCalculus.partialD i (kernel ν t)) (-1) J = _
  rw [partialD_kernel_rescale hν ht]
  simp only [average, mul_smul]
  rw [integral_smul]
  exact congrArg (fun V => -(Real.sqrt (2 * ν * t))⁻¹ • V) hc

end VelocityDetection.PeriodicSpace.Jets
end

noncomputable section
namespace VelocityDetection.PeriodicSpace.Jets
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open scoped Topology ContDiff ZeroAtInfty BigOperators
open SpatialCalculus HeatKernels

def directional {n a : ℕ} (v : Coord n) (J : compatibleJets n (a + 1)) :
    compatibleJets n a := ∑ i : Fin n, v i • differentiate i J

end VelocityDetection.PeriodicSpace.Jets
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_PeriodicHeat
attribute [-simp] _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.PeriodicSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrictL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_restrict _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic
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

theorem heatGradient_eq {a : ℕ} {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t)
    (i : Fin 2) (J : compatibleJets 2 a) :
    heatGradient ν t i J = heatDerivative hν ht i J :=
  (heatDerivative_eq_average hν ht i J).symm

theorem norm_heatGradient_le {a : ℕ} {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t)
    (i : Fin 2) (J : compatibleJets 2 a) :
    ‖heatGradient ν t i J‖ ≤
      (absoluteMoment i / Real.sqrt (2 * ν)) * (Real.sqrt t)⁻¹ * ‖J‖ := by
  rw [heatGradient_eq hν ht]
  exact norm_heatDerivative_le hν ht i J

theorem continuous_heat_joint {a : ℕ} (ν : ℝ) :
    Continuous (fun p : ℝ × compatibleJets 2 a => heat ν p.1 p.2) := by
  exact (continuous_average_joint (integrable_normal 2)).comp
    (((Real.continuous_sqrt.comp (continuous_const.mul continuous_fst)).neg).prodMk continuous_snd)

theorem continuousOn_heatGradient_joint {a : ℕ} {ν : ℝ} (hν : 0 < ν) (i : Fin 2) :
    ContinuousOn (fun p : ℝ × compatibleJets 2 a => heatGradient ν p.1 i p.2)
      (Ioi (0 : ℝ) ×ˢ univ) := by
  have hs : Continuous (fun p : ℝ × compatibleJets 2 a => Real.sqrt (2 * ν * p.1)) :=
    Real.continuous_sqrt.comp (continuous_const.mul continuous_fst)
  have hi : ContinuousOn (fun p : ℝ × compatibleJets 2 a => (Real.sqrt (2 * ν * p.1))⁻¹)
      (Ioi (0 : ℝ) ×ˢ univ) := hs.continuousOn.inv₀ (fun p hp =>
        (Real.sqrt_pos.mpr (mul_pos (mul_pos (by norm_num) hν) hp.1)).ne')
  have hc := (continuous_average_joint (a := a) (integrable_momentKernel i)).comp
    (hs.neg.prodMk continuous_snd)
  exact hi.neg.smul hc.continuousOn

end VelocityDetection.PeriodicSpace.Jets
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_PeriodicSpaceRestrictRestrict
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

def duhamel {a : ℕ} (ν : ℝ) (F : ℝ → compatibleJets 2 (a + 2)) (t : ℝ) :
    compatibleJets 2 a := ∫ r in (0 : ℝ)..t, heat ν (t-r) (restrict (by omega : a ≤ a + 2) (F r))

def extendedDuhamel {a : ℕ} (ν : ℝ) (F : ℝ → compatibleJets 2 (a + 2)) (t : ℝ) :
    compatibleJets 2 a := ∫ r in (0 : ℝ)..t, heatExtension ν (t-r) (F r)

end VelocityDetection.PeriodicSpace.Jets
end

noncomputable section
namespace VelocityDetection.PeriodicSpace
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators

theorem continuous_ofPeriodic_curve {n : ℕ} {f : ScalarField n}
    (hf : Continuous (uncurry f)) (hp : ∀ t, FactorsThrough (f t) cover) :
    Continuous (fun t => ofPeriodic (f t) (hf.comp (continuous_const.prodMk continuous_id)) (hp t)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  apply ((IsOpenQuotientMap.id.prodMap (openQuotient_cover n)).continuous_comp_iff).mp
  change Continuous (fun p : ℝ × Coord n =>
    ofPeriodic (f p.1) (hf.comp (continuous_const.prodMk continuous_id)) (hp p.1) (cover p.2))
  convert hf using 1
  all_goals try with_reducible_and_instances rfl
  funext p
  exact realLift_ofPeriodic (f p.1) (hf.comp (continuous_const.prodMk continuous_id)) (hp p.1) p.2

end VelocityDetection.PeriodicSpace
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_Cutoff
attribute [-instance] _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets _root_.OAI.VelocityDetection.TailSpace.instCompleteSpaceSubtypeProdZeroAtInftyContinuousMapCoordRealAEEqFunVolumeMemAddSubgroupLpOfNatENNRealSubmoduleCompatible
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

def stepD : ℝ → ℝ := joinAt 0 (fun _ => 0) (joinAt 1 polynomialD (fun _ => 0))

def stepDD : ℝ → ℝ := joinAt 0 (fun _ => 0) (joinAt 1 polynomialDD (fun _ => 0))

def profile (s : ℝ) : ℝ := step (2 * (1 + s)) * step (2 * (1 - s))

def profileD (s : ℝ) : ℝ :=
  2 * stepD (2 * (1 + s)) * step (2 * (1 - s)) -
  2 * step (2 * (1 + s)) * stepD (2 * (1 - s))

def profileDD (s : ℝ) : ℝ :=
  4 * stepDD (2 * (1 + s)) * step (2 * (1 - s)) -
  8 * stepD (2 * (1 + s)) * stepD (2 * (1 - s)) +
  4 * step (2 * (1 + s)) * stepDD (2 * (1 - s))

def cutoff (R : ℝ) (Y : Coord 2) : ℝ := profile (Y 0 / R) * profile (Y 1 / R)

end VelocityDetection.Cutoff
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_MovingCutoff
attribute [-instance] _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets _root_.OAI.VelocityDetection.TailSpace.instCompleteSpaceSubtypeProdZeroAtInftyContinuousMapCoordRealAEEqFunVolumeMemAddSubgroupLpOfNatENNRealSubmoduleCompatible
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.MovingCutoff
open scoped BigOperators Topology ContDiff
open Set Function Filter
open MeasureTheory SpatialCalculus

def capture (R : ℝ) (c : ℝ → Coord 2) (ρ : ScalarField 2) (t : ℝ) : ℝ :=
  ∫ X, Cutoff.cutoff R (X - c t) * ρ t X

end VelocityDetection.MovingCutoff
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_WeakVolterra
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
variable {T : ℝ} (hT : 0 ≤ T)
variable (K : ℝ → ℝ → E →L[ℝ] E) (β : ℝ → ℝ)
variable (hK : ContinuousOn (fun p : ℝ × ℝ × E => K p.1 p.2.1 p.2.2) (Ioi (0 : ℝ) ×ˢ univ))
variable (hβ : IntegrableOn β (Ioc (0 : ℝ) T))
variable (hβ0 : ∀ s ∈ Ioc (0 : ℝ) T, 0 ≤ β s)
variable (hbound : ∀ s ∈ Ioc (0 : ℝ) T, ∀ r : ℝ, ∀ v : E, ‖K s r v‖ ≤ β s * ‖v‖)

include hK hβ hβ0 hbound

theorem norm_operator_apply_le (q : Curve T E) :
    ‖operator hT K β hK hβ hβ0 hbound q‖ ≤ (∫ s in Ioc (0 : ℝ) T, β s) * ‖q‖ := by
  apply (ContinuousMap.norm_le _ (mul_nonneg
    (integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Ioc).mono
      (fun s hs => hβ0 s hs))) (norm_nonneg q))).mpr
  intro t
  exact norm_raw_le hT K β hK hβ hβ0 hbound q t.val

end VelocityDetection.WeakVolterra
end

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
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {T : ℝ} (hT : 0 ≤ T) (K : ℝ → ℝ → E →L[ℝ] E)

theorem raw_weight [CompleteSpace E] (σ : ℝ) (q : Curve T E) {t : ℝ} (ht : t ∈ Icc 0 T) :
    raw hT K (weight σ q) t = Real.exp (σ * t) • raw hT (dampKernel K σ) q t := by
  rw [raw_eq_integral hT K _ ht, raw_eq_integral hT (dampKernel K σ) _ ht,
    ← integral_smul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hts : t - s ∈ Icc (0 : ℝ) T := ⟨sub_nonneg.mpr hs.2, by linarith [ht.2, hs.1]⟩
  rw [extend_of_mem hT _ hts, extend_of_mem hT _ hts, weight_apply, map_smul]
  simp only [dampKernel, smul_apply, smul_smul, ← Real.exp_add]
  congr 2
  ring

end VelocityDetection.WeakVolterra
end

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
variable {T : ℝ} (hT : 0 ≤ T) (K : ℝ → ℝ → E →L[ℝ] E)
variable (β : ℝ → ℝ)
variable (hK : ContinuousOn (fun p : ℝ × ℝ × E => K p.1 p.2.1 p.2.2) (Ioi (0 : ℝ) ×ˢ univ))
variable (hβ : IntegrableOn β (Ioc (0 : ℝ) T))
variable (hβ0 : ∀ s ∈ Ioc (0 : ℝ) T, 0 ≤ β s)
variable (hbound : ∀ s ∈ Ioc (0 : ℝ) T, ∀ r : ℝ, ∀ v : E, ‖K s r v‖ ≤ β s * ‖v‖)

theorem existsUnique_of_small (hsmall : (∫ s in Ioc (0 : ℝ) T, β s) < 1)
    (g : Curve T E) :
    ∃! q : Curve T E, q = g + operator hT K β hK hβ hβ0 hbound q := by
  let B := operator hT K β hK hβ hβ0 hbound
  let b : NNReal := ⟨∫ s in Ioc (0 : ℝ) T, β s,
    integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Ioc).mono (fun s hs => hβ0 s hs))⟩
  have hc : ContractingWith b (fun q => g + B q) := by
    refine ⟨hsmall, lipschitzWith_iff_norm_sub_le.mpr ?_⟩
    intro q r
    change ‖(g + B q) - (g + B r)‖ ≤ (∫ s in Ioc (0 : ℝ) T, β s) * ‖q - r‖
    rw [add_sub_add_left_eq_sub, ← map_sub]
    exact norm_operator_apply_le hT K β hK hβ hβ0 hbound (q - r)
  refine ⟨hc.fixedPoint (fun q => g + B q), hc.fixedPoint_isFixedPt.symm, ?_⟩
  intro q hq
  exact hc.fixedPoint_unique hq.symm

end VelocityDetection.WeakVolterra
end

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

theorem existsUnique (g : Curve T E) :
    ∃! q : Curve T E, q = g + operator hT K β hK hβ hβ0 hbound q := by
  obtain ⟨n, hn⟩ := ((tendsto_integral_dampBound β hβ hβ0).eventually_lt_const
    (by norm_num : (0 : ℝ) < 1)).exists
  let σ : ℝ := n
  have hσ : 0 ≤ σ := Nat.cast_nonneg n
  let Kd := dampKernel K σ
  let bd := dampBound β σ
  have hc := continuousOn_dampKernel K hK σ
  have hi := integrableOn_dampBound β hβ hβ0 hσ
  have hb0 := fun s hs => dampBound_nonneg β hβ0 σ (s := s) hs
  have hb := fun s hs r v => norm_dampKernel_le K β hbound σ (s := s) hs r v
  let A := operator hT K β hK hβ hβ0 hbound
  let D := operator hT Kd bd hc hi hb0 hb
  have hcon (q : Curve T E) : weight σ (D q) = A (weight σ q) := by
    ext t
    exact (raw_weight hT K σ q t.property).symm
  obtain ⟨q, hq, huq⟩ := existsUnique_of_small hT Kd bd hc hi hb0 hb hn (weight (-σ) g)
  refine ⟨weight σ q, ?_, ?_⟩
  · change q = weight (-σ) g + D q at hq
    have hh := congrArg (weight σ) hq
    simpa only [weight_add, weight_weight, add_neg_cancel, weight_zero, hcon] using hh
  · intro y hy
    have hdinv : weight σ (D (weight (-σ) y)) = A y := by
      simpa only [weight_weight, add_neg_cancel, weight_zero] using hcon (weight (-σ) y)
    have hyq : weight (-σ) y = weight (-σ) g + D (weight (-σ) y) := by
      have hh := congrArg (weight (-σ)) hy
      rw [weight_add, ← hdinv, weight_neg_weight] at hh
      exact hh
    have heq := congrArg (weight σ) (huq _ hyq)
    simpa only [weight_weight, add_neg_cancel, weight_zero] using heq

include hK hβ hβ0 hbound in

theorem existsUnique_pointwise (g : Curve T E) :
    ∃! q : Curve T E, ∀ t : Icc (0 : ℝ) T,
      q t = g t + ∫ s in Ioc (0 : ℝ) t.val, K s (t.val - s) (extend hT q (t.val - s)) := by
  have heq (q : Curve T E) : (q = g + operator hT K β hK hβ hβ0 hbound q) ↔
      (∀ t : Icc (0 : ℝ) T,
        q t = g t + ∫ s in Ioc (0 : ℝ) t.val, K s (t.val - s) (extend hT q (t.val - s))) := by
    rw [ContinuousMap.ext_iff]
    simp only [ContinuousMap.add_apply, operator_apply]
    exact forall_congr' (fun t => by rw [raw_eq_integral hT K _ t.property])
  exact (existsUnique_congr heq).mp (existsUnique hT K β hK hβ hβ0 hbound g)

end VelocityDetection.WeakVolterra
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_MildScalar
attribute [-instance] _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets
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
open HeatKernels TailSpace.Jets WeakVolterra
variable {T : ℝ} {a : ℕ} (hT : 0 ≤ T) {ν : ℝ} (hν : 0 < ν)
variable (W : Fin 2 → TimeCurve T a)

include hν in

theorem continuousOn_driftKernel :
    ContinuousOn (fun p : ℝ × ℝ × E a => driftKernel hT (ν := ν) W p.1 p.2.1 p.2.2)
      (Ioi (0 : ℝ) ×ˢ univ) := by
  simp only [driftKernel_apply]
  apply ContinuousOn.neg
  apply continuousOn_finsetSum
  intro i _
  have hmul : Continuous (fun p : ℝ × ℝ × E a =>
      product (extend hT (W i) p.2.1) p.2.2) :=
    ((productL 2 a).continuous.comp
      ((continuous_extend hT (W i)).comp continuous_snd.fst)).clm_apply continuous_snd.snd
  apply (continuousOn_heatGradient_joint hν i).comp
    (continuous_fst.prodMk hmul).continuousOn
  intro p hp
  exact ⟨hp.1, mem_univ _⟩

def driftConstant : ℝ :=
  ∑ i : Fin 2, (absoluteMoment i / Real.sqrt (2 * ν)) * ((2 : ℝ)^a * ‖W i‖)

def driftBound (s : ℝ) : ℝ := driftConstant (ν := ν) W * (Real.sqrt s)⁻¹

theorem driftConstant_nonneg : 0 ≤ driftConstant (ν := ν) W := by
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg (div_nonneg (absoluteMoment_nonneg i) (Real.sqrt_nonneg _)) (by positivity)

theorem driftBound_nonneg (s : ℝ) : 0 ≤ driftBound (ν := ν) W s :=
  mul_nonneg (driftConstant_nonneg W) (inv_nonneg.mpr (Real.sqrt_nonneg s))

include hT in

theorem integrableOn_driftBound : IntegrableOn (driftBound (ν := ν) W) (Ioc (0 : ℝ) T) :=
  (integrableOn_inv_sqrt hT).const_mul _

include hν in

theorem norm_driftKernel_le {s : ℝ} (hs : 0 < s) (r : ℝ) (J : E a) :
    ‖driftKernel hT (ν := ν) W s r J‖ ≤ driftBound (ν := ν) W s * ‖J‖ := by
  rw [driftKernel_apply, norm_neg]
  apply (norm_sum_le _ _).trans
  calc
    (∑ i : Fin 2, ‖heatGradient ν s i (product (extend hT (W i) r) J)‖) ≤
        ∑ i : Fin 2, ((absoluteMoment i / Real.sqrt (2 * ν)) *
          ((2 : ℝ)^a * ‖W i‖)) * (Real.sqrt s)⁻¹ * ‖J‖ := by
      apply Finset.sum_le_sum
      intro i _
      calc
        ‖heatGradient ν s i (product (extend hT (W i) r) J)‖ ≤
            (absoluteMoment i / Real.sqrt (2 * ν)) * (Real.sqrt s)⁻¹ *
              ‖product (extend hT (W i) r) J‖ := norm_heatGradient_le hν hs i _
        _ ≤ (absoluteMoment i / Real.sqrt (2 * ν)) * (Real.sqrt s)⁻¹ *
              ((2 : ℝ)^a * ‖W i‖ * ‖J‖) := by
          apply mul_le_mul_of_nonneg_left
          · apply (norm_product_le _ _).trans
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (norm_extend_le hT (W i) r) (by positivity)) (norm_nonneg J)
          · exact mul_nonneg (div_nonneg (absoluteMoment_nonneg i) (Real.sqrt_nonneg _)) (by positivity)
        _ = _ := by ring
    _ = driftBound (ν := ν) W s * ‖J‖ := by simp only [driftBound, driftConstant, Finset.sum_mul]

def sourceKernel (ν s _r : ℝ) : E a →L[ℝ] E a := heat (a := a) ν s

theorem continuous_sourceKernel (ν : ℝ) :
    Continuous (fun p : ℝ × ℝ × E a => sourceKernel (a := a) ν p.1 p.2.1 p.2.2) := by
  change Continuous ((fun r : ℝ × E a => heat ν r.1 r.2) ∘
    (fun p : ℝ × ℝ × E a => (p.1, p.2.2)))
  apply Continuous.comp
  · exact continuous_heat_joint (a := a) ν
  · exact continuous_fst.prodMk continuous_snd.snd

def sourceCurve (g : TimeCurve T a) : TimeCurve T a :=
  operator hT (sourceKernel ν) (fun _ => 1) (continuous_sourceKernel ν).continuousOn
    (integrableOn_const (measure_Ioc_lt_top).ne) (fun _ _ => zero_le_one)
    (fun s _ r J => by simpa only [one_mul, sourceKernel] using norm_heat_le (a := a) ν s J) g

theorem sourceCurve_apply (g : TimeCurve T a) (t : Icc (0 : ℝ) T) :
    sourceCurve hT (ν := ν) g t =
      ∫ s in Ioc (0 : ℝ) t.val, heat ν s (extend hT g (t.val - s)) :=
  raw_eq_integral hT (sourceKernel ν) g t.property

include hν in

theorem existsUnique_mild (g : TimeCurve T a) :
    ∃! q : TimeCurve T a, ∀ t : Icc (0 : ℝ) T,
      q t = (∫ s in Ioc (0 : ℝ) t.val, heat ν s (extend hT g (t.val - s))) -
        ∫ s in Ioc (0 : ℝ) t.val,
          ∑ i : Fin 2, heatGradient ν s i
            (product (extend hT (W i) (t.val - s)) (extend hT q (t.val - s))) := by
  have heq (q : TimeCurve T a) : (∀ t : Icc (0 : ℝ) T,
        q t = sourceCurve hT (ν := ν) g t +
          ∫ s in Ioc (0 : ℝ) t.val,
            driftKernel hT (ν := ν) W s (t.val - s) (extend hT q (t.val - s))) ↔
      (∀ t : Icc (0 : ℝ) T,
        q t = (∫ s in Ioc (0 : ℝ) t.val, heat ν s (extend hT g (t.val - s))) -
          ∫ s in Ioc (0 : ℝ) t.val,
            ∑ i : Fin 2, heatGradient ν s i
              (product (extend hT (W i) (t.val - s)) (extend hT q (t.val - s)))) := by
    simp only [sourceCurve_apply, driftKernel_apply, integral_neg, sub_eq_add_neg]
  exact (existsUnique_congr heq).mp (existsUnique_pointwise hT (driftKernel hT (ν := ν) W)
    (driftBound (ν := ν) W) (continuousOn_driftKernel hT hν W)
    (integrableOn_driftBound hT W) (fun s _ => driftBound_nonneg W s)
    (fun s hs r J => norm_driftKernel_le hT hν W hs.1 r J) (sourceCurve hT (ν := ν) g))

end VelocityDetection.MildScalar
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_MildScalarMild
attribute [-instance] _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets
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

def Mild (hT : 0 ≤ T) (ν : ℝ) (W : Fin 2 → TimeCurve T a)
    (g q : TimeCurve T a) : Prop := ∀ t : Icc (0 : ℝ) T,
  q t = sourceCurve hT (ν := ν) g t +
    ∫ s in Ioc (0 : ℝ) t.val,
      driftKernel hT (ν := ν) W s (t.val - s) (extend hT q (t.val - s))

def evolution (hT : 0 ≤ T) (hν : 0 < ν) (W : Fin 2 → TimeCurve T a)
    (g : TimeCurve T a) : TimeCurve T a := (existsUnique_mild hT hν W g).exists.choose

end VelocityDetection.MildScalar
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_MildScalarSupportedData
attribute [-instance] _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets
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

def finiteSolution {T : ℝ} (hT : 0 ≤ T) (a : ℕ) : TimeCurve T a :=
  evolution hT hν (fun i => (W i).curve T a) (g.curve T a)

def globalJets (a : ℕ) (t : ℝ) : E a :=
  finiteSolution hν W g (show 0 ≤ max t 0 + 1 by positivity) a
    ⟨max t 0, le_max_right _ _, by linarith⟩

def scalar : ScalarField 2 := fun t => value (globalJets hν W g 0 t)

end VelocityDetection.MildScalar
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_TailSpaceNormValueLe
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

def directional {n a : ℕ} (v : Coord n) (J : compatibleJets n (a + 1)) :
    compatibleJets n a := ∑ i : Fin n, v i • differentiate i J

end VelocityDetection.TailSpace.Jets
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_TailSpaceHeatExtension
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

def duhamel {a : ℕ} (ν : ℝ) (F : ℝ → compatibleJets 2 (a + 2)) (t : ℝ) :
    compatibleJets 2 a := ∫ r in (0 : ℝ)..t, heat ν (t-r) (restrict (by omega : a ≤ a + 2) (F r))

def extendedDuhamel {a : ℕ} (ν : ℝ) (F : ℝ → compatibleJets 2 (a + 2)) (t : ℝ) :
    compatibleJets 2 a := ∫ r in (0 : ℝ)..t, heatExtension ν (t-r) (F r)

end VelocityDetection.TailSpace.Jets
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_MildScalarTimeDerivative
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
open TailSpace.Jets

def timeDerivative (d : SupportedData) : SupportedData where
  scalar t X := JointCalculus.dAlong (1,0) (uncurry d.scalar) (t,X)
  smooth := by
    convert JointCalculus.contDiff_dAlong (1,0) d.smooth using 1
    all_goals try with_reducible_and_instances rfl
    rfl
  support := d.support.dAlong (1,0)

end VelocityDetection.MildScalar.SupportedData
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_MildScalarGlobalJetsClamp
attribute [-instance] _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets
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

def pdeSource (a : ℕ) (t : ℝ) : E a :=
  g.jets a t - ∑ i : Fin 2, differentiate i
    (product ((W i).jets (a+1) t) (globalJets hν W g (a+1) t))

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

def timeGenerator (a : ℕ) (t : ℝ) : E a :=
  ν • laplaceJet (globalJets hν W g (a+2) t) + pdeSource hν W g a t

end VelocityDetection.MildScalar
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_MildScalarContDiffScalar
attribute [-instance] _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets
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
open TailSpace.Jets WeakVolterra SpatialCalculus
variable {ν : ℝ} (hν : 0 < ν) (W : Fin 2 → SupportedData) (g : SupportedData)

def entryTailL {a : ℕ} (k : ℕ) (hk : k ≤ a) (w : Fin k → Fin 2) :
    E a →L[ℝ] TailSpace.compatible 2 :=
  LinearMap.mkContinuous
    { toFun := fun J : E a => entry J k hk w
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
    1 (fun J : E a => by
      change ‖entry J k hk w‖ ≤ 1 * ‖J‖
      rw [one_mul]
      exact norm_entry_le J k hk w)

end VelocityDetection.MildScalar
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

def UniformTails {n : ℕ} (ρ : ScalarField n) : Prop :=
  ∀ T : ℝ, 0 ≤ T → ∀ ε : ℝ, 0 < ε → ∃ K : Set (Coord n), IsCompact K ∧
    ∀ t ∈ Icc (0 : ℝ) T, ∀ X ∉ K, |ρ t X| < ε

end VelocityDetection.ParabolicComparison
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_RoutingSupport
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.RoutingArray
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
open scoped Topology ContDiff BigOperators ZeroAtInfty
open Expanding UniformDerivatives JointCalculus SmoothProfiles TailSpace
variable (A : RoutingData) (ν : ℝ)

def scalarSolution (hν : 0 < ν) (p : Coord 2) : ScalarField 2 :=
  MildScalar.scalar hν (driftData A ν hν) (impulseData p)

def velocity (hν : 0 < ν) (p : Coord 2) : VectorField 3 :=
  liftVelocity (field A ν) (scalarSolution A ν hν p)

end VelocityDetection.RoutingArray
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_RoutingArrayTrace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.RoutingArray
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
open scoped Topology ContDiff BigOperators ZeroAtInfty
open Expanding MovingCutoff SmoothProfiles SpatialCalculus
variable (A : RoutingData) (ν : ℝ) (tr : Trace A)

def Trace.Stops {A : RoutingData} (tr : Trace A) : Prop := ∃ n, tr.stopped n = true

def point (n : ℕ) : Coord 2 :=
  ![spacing ν A.K A.D n * tr.address n, tr.sign n * spacing ν A.K A.D n]

def loss : ℝ := ν * 3000 * ((initialRadius ν A.K A.D)⁻¹ ^ 2 +
  ∑' n : ℕ, duration ν A.K A.D n / radius ν A.K A.D n ^ 2)

end VelocityDetection.RoutingArray
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_PeriodicComparison
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.PeriodicComparison
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators
open PeriodicSpace SpatialCalculus

def residual {n : ℕ} (ν : ℝ) (a : VectorField n) (ρ : ScalarField n) : ScalarField n :=
  fun t X => deriv (fun s => ρ s X) t + advection a ρ t X - ν * laplacian ρ t X

end VelocityDetection.PeriodicComparison
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_PeriodicMild
attribute [-simp] _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.PeriodicSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrictL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_restrict _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic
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
open HeatKernels PeriodicSpace.Jets WeakVolterra
variable {T : ℝ} {a : ℕ} (hT : 0 ≤ T) {ν : ℝ} (hν : 0 < ν)
variable (W : Fin 2 → TimeCurve T a)

@[simp] theorem driftKernel_apply (s r : ℝ) (J : E a) :
    driftKernel hT (ν := ν) W s r J =
      -∑ i : Fin 2, heatGradient ν s i (product (extend hT (W i) r) J) := by
  simp [driftKernel]

include hν in

theorem continuousOn_driftKernel :
    ContinuousOn (fun p : ℝ × ℝ × E a => driftKernel hT (ν := ν) W p.1 p.2.1 p.2.2)
      (Ioi (0 : ℝ) ×ˢ univ) := by
  simp only [driftKernel_apply]
  apply ContinuousOn.neg
  apply continuousOn_finsetSum
  intro i _
  have hmul : Continuous (fun p : ℝ × ℝ × E a =>
      product (extend hT (W i) p.2.1) p.2.2) :=
    ((productL 2 a).continuous.comp
      ((continuous_extend hT (W i)).comp continuous_snd.fst)).clm_apply continuous_snd.snd
  apply (continuousOn_heatGradient_joint hν i).comp
    (continuous_fst.prodMk hmul).continuousOn
  intro p hp
  exact ⟨hp.1, mem_univ _⟩

def driftConstant : ℝ :=
  ∑ i : Fin 2, (absoluteMoment i / Real.sqrt (2 * ν)) * ((2 : ℝ)^a * ‖W i‖)

def driftBound (s : ℝ) : ℝ := driftConstant (ν := ν) W * (Real.sqrt s)⁻¹

theorem driftConstant_nonneg : 0 ≤ driftConstant (ν := ν) W := by
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg (div_nonneg (absoluteMoment_nonneg i) (Real.sqrt_nonneg _)) (by positivity)

theorem driftBound_nonneg (s : ℝ) : 0 ≤ driftBound (ν := ν) W s :=
  mul_nonneg (driftConstant_nonneg W) (inv_nonneg.mpr (Real.sqrt_nonneg s))

include hT in

theorem integrableOn_driftBound : IntegrableOn (driftBound (ν := ν) W) (Ioc (0 : ℝ) T) :=
  (integrableOn_inv_sqrt hT).const_mul _

include hν in

theorem norm_driftKernel_le {s : ℝ} (hs : 0 < s) (r : ℝ) (J : E a) :
    ‖driftKernel hT (ν := ν) W s r J‖ ≤ driftBound (ν := ν) W s * ‖J‖ := by
  rw [driftKernel_apply, norm_neg]
  apply (norm_sum_le _ _).trans
  calc
    (∑ i : Fin 2, ‖heatGradient ν s i (product (extend hT (W i) r) J)‖) ≤
        ∑ i : Fin 2, ((absoluteMoment i / Real.sqrt (2 * ν)) *
          ((2 : ℝ)^a * ‖W i‖)) * (Real.sqrt s)⁻¹ * ‖J‖ := by
      apply Finset.sum_le_sum
      intro i _
      calc
        ‖heatGradient ν s i (product (extend hT (W i) r) J)‖ ≤
            (absoluteMoment i / Real.sqrt (2 * ν)) * (Real.sqrt s)⁻¹ *
              ‖product (extend hT (W i) r) J‖ := norm_heatGradient_le hν hs i _
        _ ≤ (absoluteMoment i / Real.sqrt (2 * ν)) * (Real.sqrt s)⁻¹ *
              ((2 : ℝ)^a * ‖W i‖ * ‖J‖) := by
          apply mul_le_mul_of_nonneg_left
          · apply (norm_product_le _ _).trans
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (norm_extend_le hT (W i) r) (by positivity)) (norm_nonneg J)
          · exact mul_nonneg (div_nonneg (absoluteMoment_nonneg i) (Real.sqrt_nonneg _)) (by positivity)
        _ = _ := by ring
    _ = driftBound (ν := ν) W s * ‖J‖ := by simp only [driftBound, driftConstant, Finset.sum_mul]

def sourceKernel (ν s _r : ℝ) : E a →L[ℝ] E a := heat (a := a) ν s

theorem continuous_sourceKernel (ν : ℝ) :
    Continuous (fun p : ℝ × ℝ × E a => sourceKernel (a := a) ν p.1 p.2.1 p.2.2) := by
  change Continuous ((fun r : ℝ × E a => heat ν r.1 r.2) ∘
    (fun p : ℝ × ℝ × E a => (p.1, p.2.2)))
  apply Continuous.comp
  · exact continuous_heat_joint (a := a) ν
  · exact continuous_fst.prodMk continuous_snd.snd

def sourceCurve (g : TimeCurve T a) : TimeCurve T a :=
  operator hT (sourceKernel ν) (fun _ => 1) (continuous_sourceKernel ν).continuousOn
    (integrableOn_const (measure_Ioc_lt_top).ne) (fun _ _ => zero_le_one)
    (fun s _ _ J => by simpa only [one_mul, sourceKernel] using norm_heat_le (a := a) ν s J) g

theorem sourceCurve_apply (g : TimeCurve T a) (t : Icc (0 : ℝ) T) :
    sourceCurve hT (ν := ν) g t =
      ∫ s in Ioc (0 : ℝ) t.val, heat ν s (extend hT g (t.val - s)) :=
  raw_eq_integral hT (sourceKernel ν) g t.property

include hν in

theorem existsUnique_mild (g : TimeCurve T a) :
    ∃! q : TimeCurve T a, ∀ t : Icc (0 : ℝ) T,
      q t = (∫ s in Ioc (0 : ℝ) t.val, heat ν s (extend hT g (t.val - s))) -
        ∫ s in Ioc (0 : ℝ) t.val,
          ∑ i : Fin 2, heatGradient ν s i
            (product (extend hT (W i) (t.val - s)) (extend hT q (t.val - s))) := by
  have heq (q : TimeCurve T a) : (∀ t : Icc (0 : ℝ) T,
        q t = sourceCurve hT (ν := ν) g t +
          ∫ s in Ioc (0 : ℝ) t.val,
            driftKernel hT (ν := ν) W s (t.val - s) (extend hT q (t.val - s))) ↔
      (∀ t : Icc (0 : ℝ) T,
        q t = (∫ s in Ioc (0 : ℝ) t.val, heat ν s (extend hT g (t.val - s))) -
          ∫ s in Ioc (0 : ℝ) t.val,
            ∑ i : Fin 2, heatGradient ν s i
              (product (extend hT (W i) (t.val - s)) (extend hT q (t.val - s)))) := by
    simp only [sourceCurve_apply, driftKernel_apply, integral_neg, sub_eq_add_neg]
  exact (existsUnique_congr heq).mp (existsUnique_pointwise hT (driftKernel hT (ν := ν) W)
    (driftBound (ν := ν) W) (continuousOn_driftKernel hT hν W)
    (integrableOn_driftBound hT W) (fun s _ => driftBound_nonneg W s)
    (fun s hs r J => norm_driftKernel_le hT hν W hs.1 r J) (sourceCurve hT (ν := ν) g))

end VelocityDetection.PeriodicMild
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_PeriodicSpaceOfPeriodicCurve
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.PeriodicSpace.Jets
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators
open SpatialCalculus

theorem continuous_ofPeriodicCurve (a : ℕ) {f : ScalarField 2}
    (hf : ContDiff ℝ ∞ (uncurry f)) (hp : ∀ t, FactorsThrough (f t) cover) :
    Continuous (ofPeriodicCurve a hf hp) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro ⟨k,w⟩
  exact continuous_ofPeriodic_curve (f := fun t => wordPartial w (f t))
    (contDiff_uncurry_wordPartial hf w).continuous
    (fun t => periodic_wordPartial (hf.comp (contDiff_const.prodMk contDiff_id)) (hp t) w)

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

def trace : RoutingArray.Trace (data hN hb table m) where
  address n := History.address (capacity b (m + 1) n) (History.orbit hb table ⟨c₀, 0⟩ n)
  stopped n := (lookup hb table (History.orbit hb table ⟨c₀, 0⟩ n).tape).isNone
  instruction n h := History.activeOf hb table _
    (History.orbit_fits hb table (by omega) c₀ hc₀ n) h
  source_eq n h := by
    change History.address _ (History.config (History.activeOf hb table _ _ h).val) = _
    rw [History.config_activeOf]
  target_eq n h := by
    change History.address _ (History.target hb table (History.activeOf hb table _ _ h)) = _
    rw [History.target_activeOf, History.orbit_succ, capacity_succ]
  sign_eq n h := by
    change sign hb table (History.target hb table (History.activeOf hb table _ _ h)) = _
    rw [History.target_activeOf, History.orbit_succ]
    simp only [sign, Option.isNone_iff_eq_none]

def initialPoint (ν : ℝ) : Coord 2 :=
  ![Expanding.spacing ν (K N b m) (D N b) 0 *
      History.address (capacity b (m + 1) 0) ⟨c₀, 0⟩,
    -Expanding.spacing ν (K N b m) (D N b) 0]

end VelocityDetection.HistoryRouting
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_MachineCylinder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.MachineCylinder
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
open Set Function MeasureTheory
open Turing Stacks
variable {b N : ℕ} [NeZero b] [NeZero N]

def data (M : TM0.Machine (Fin b) (Fin N)) (w : List (Fin b)) : RoutingData :=
  HistoryRouting.data (by omega : 0 < N + 1) (NeZero.pos b) (MachineHistory.table M) w.length

def initialPoint (ν : ℝ) (w : List (Fin b)) : Coord 2 :=
  HistoryRouting.initialPoint (N := N + 1) (b := b) w.length (MachineHistory.initial w) ν

def force (ν : ℝ) (M : TM0.Machine (Fin b) (Fin N)) (w : List (Fin b)) : VectorField 3 :=
  RoutingArray.force (data M w) ν (initialPoint (N := N) ν w)

def velocity (ν : ℝ) (hν : 0 < ν) (M : TM0.Machine (Fin b) (Fin N))
    (w : List (Fin b)) : VectorField 3 :=
  RoutingArray.velocity (data M w) ν hν (initialPoint (N := N) ν w)

end VelocityDetection.MachineCylinder
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_PeriodicMildMild
attribute [-simp] _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.PeriodicSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_restrict _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic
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

def Mild (hT : 0 ≤ T) (ν : ℝ) (W : Fin 2 → TimeCurve T a)
    (g q : TimeCurve T a) : Prop := ∀ t : Icc (0 : ℝ) T,
  q t = sourceCurve hT (ν := ν) g t +
    ∫ s in Ioc (0 : ℝ) t.val,
      driftKernel hT (ν := ν) W s (t.val - s) (extend hT q (t.val - s))

def evolution (hT : 0 ≤ T) (hν : 0 < ν) (W : Fin 2 → TimeCurve T a)
    (g : TimeCurve T a) : TimeCurve T a := (existsUnique_mild hT hν W g).exists.choose

def lowerCurve (hab : a ≤ b) (q : TimeCurve T b) : TimeCurve T a :=
  ⟨fun t => restrict hab (q t), (restrictL hab).continuous.comp q.continuous⟩

@[simp] theorem lowerCurve_apply (hab : a ≤ b) (q : TimeCurve T b) (t : Icc (0 : ℝ) T) :
    lowerCurve hab q t = restrict hab (q t) := rfl

@[simp] theorem extend_lowerCurve (hT : 0 ≤ T) (hab : a ≤ b) (q : TimeCurve T b) (r : ℝ) :
    extend hT (lowerCurve hab q) r = restrict hab (extend hT q r) := rfl

def shortCurve (hST : S ≤ T) (q : TimeCurve T a) : TimeCurve S a :=
  ⟨fun t => q ⟨t.val, t.property.1, t.property.2.trans hST⟩,
    q.continuous.comp (continuous_subtype_val.subtype_mk _)⟩

@[simp] theorem shortCurve_apply (hST : S ≤ T) (q : TimeCurve T a) (t : Icc (0 : ℝ) S) :
    shortCurve hST q t = q ⟨t.val, t.property.1, t.property.2.trans hST⟩ := rfl

end VelocityDetection.PeriodicMild
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_PeriodicMildPeriodicData
attribute [-simp] _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero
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

structure PeriodicData where
  scalar : ScalarField 2
  smooth : ContDiff ℝ ∞ (uncurry scalar)
  periodic : ∀ t, FactorsThrough (scalar t) PeriodicSpace.cover

end VelocityDetection.PeriodicMild
end

noncomputable section
namespace VelocityDetection.PeriodicMild.PeriodicData
open Set Function Filter MeasureTheory
open scoped Topology ContDiff ZeroAtInfty BigOperators
open PeriodicSpace.Jets WeakVolterra

def jets (d : PeriodicData) (a : ℕ) (t : ℝ) : E a :=
  ofPeriodicCurve a d.smooth d.periodic t

@[simp] theorem jets_value (d : PeriodicData) (a : ℕ) (t : ℝ) :
    value (d.jets a t) = d.scalar t := value_ofPeriodicCurve _ _ _ _

theorem continuous_jets (d : PeriodicData) (a : ℕ) : Continuous (d.jets a) :=
  continuous_ofPeriodicCurve a d.smooth d.periodic

@[simp] theorem restrict_jets (d : PeriodicData) {a b : ℕ} (hab : a ≤ b) (t : ℝ) :
    restrict hab (d.jets b t) = d.jets a t :=
  restrict_ofPeriodicCurve hab d.smooth d.periodic t

def curve (d : PeriodicData) (T : ℝ) (a : ℕ) : TimeCurve T a :=
  ⟨fun t => d.jets a t.val, (d.continuous_jets a).comp continuous_subtype_val⟩

@[simp] theorem curve_apply (d : PeriodicData) (T : ℝ) (a : ℕ) (t : Icc (0 : ℝ) T) :
    d.curve T a t = d.jets a t.val := rfl

@[simp] theorem lower_curve (d : PeriodicData) (T : ℝ) {a b : ℕ} (hab : a ≤ b) :
    lowerCurve hab (d.curve T b) = d.curve T a := by
  apply ContinuousMap.ext
  intro t
  exact d.restrict_jets hab t.val

@[simp] theorem short_curve (d : PeriodicData) {S T : ℝ} (hST : S ≤ T) (a : ℕ) :
    shortCurve hST (d.curve T a) = d.curve S a := rfl

end VelocityDetection.PeriodicMild.PeriodicData
end

noncomputable section
namespace VelocityDetection.PeriodicMild
open Set Function Filter MeasureTheory
open scoped Topology ContDiff ZeroAtInfty BigOperators
open PeriodicSpace.Jets WeakVolterra
variable {ν : ℝ} (hν : 0 < ν) (W : Fin 2 → PeriodicData) (g : PeriodicData)

def finiteSolution {T : ℝ} (hT : 0 ≤ T) (a : ℕ) : TimeCurve T a :=
  evolution hT hν (fun i => (W i).curve T a) (g.curve T a)

def globalJets (a : ℕ) (t : ℝ) : E a :=
  finiteSolution hν W g (show 0 ≤ max t 0 + 1 by positivity) a
    ⟨max t 0, le_max_right _ _, by linarith⟩

def scalar : ScalarField 2 := fun t => value (globalJets hν W g 0 t)

end VelocityDetection.PeriodicMild
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_PeriodicMildTimeDerivative
attribute [-simp] _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero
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

def timeDerivative (d : PeriodicData) : PeriodicData where
  scalar t X := JointCalculus.dAlong (1,0) (uncurry d.scalar) (t,X)
  smooth := by
    convert JointCalculus.contDiff_dAlong (1,0) d.smooth using 1
    all_goals try with_reducible_and_instances rfl
    rfl
  periodic := by
    intro t X Y hXY
    have hd (Z : Coord 2) : HasDerivAt (fun s => d.scalar s Z)
        (JointCalculus.dAlong (1,0) (uncurry d.scalar) (t,Z)) t := by
      simpa only [comp_def, id_eq, uncurry_apply_pair, JointCalculus.dAlong] using
        (d.smooth.differentiable (by simp) (t,Z)).hasFDerivAt.comp_hasDerivAt t
          ((hasDerivAt_id t).prodMk (hasDerivAt_const t Z))
    dsimp only
    rw [← (hd X).deriv, ← (hd Y).deriv]
    congr 1
    funext r
    exact d.periodic r hXY

end VelocityDetection.PeriodicMild.PeriodicData
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_PeriodicMildGlobalJetsClamp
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

def pdeSource (a : ℕ) (t : ℝ) : E a :=
  g.jets a t - ∑ i : Fin 2, differentiate i
    (product ((W i).jets (a+1) t) (globalJets hν W g (a+1) t))

end VelocityDetection.PeriodicMild
end

noncomputable section
namespace VelocityDetection.PeriodicMild
open Set Function Filter MeasureTheory
open scoped Topology ContDiff ZeroAtInfty BigOperators
open PeriodicSpace.Jets WeakVolterra
variable {ν : ℝ} (hν : 0 < ν) (W : Fin 2 → PeriodicData) (g : PeriodicData)

def timeGenerator (a : ℕ) (t : ℝ) : E a :=
  ν • laplaceJet (globalJets hν W g (a+2) t) + pdeSource hν W g a t

end VelocityDetection.PeriodicMild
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

def fieldFamily (hν : 0 ≤ ν) : TimeBlocks.Family (n := 2) (E := Coord 2) where
  term := BurstBlock.field A ν
  smooth := BurstBlock.contDiff_field A ν
  before := fun k _ ht => BurstBlock.field_zero A ν k (Or.inl (localTime_before A ν hν k ht))
  after := fun k _ ht => BurstBlock.field_zero A ν k (Or.inr (localTime_after A ν hν k ht))

def sourceFamily (hν : 0 ≤ ν) (q : ℕ) : TimeBlocks.Family (n := 2) (E := ℝ) where
  term := BurstBlock.source A ν q
  smooth := BurstBlock.contDiff_source A ν q
  before := fun k _ ht => BurstBlock.source_zero A ν q k (Or.inl (localTime_before A ν hν k ht))
  after := fun k _ ht => BurstBlock.source_zero A ν q k (Or.inr (localTime_after A ν hν k ht))

def field : VectorField 2 := fun t X => ∑' k : ℕ, BurstBlock.field A ν k t X

def source (q : ℕ) : ScalarField 2 := fun t X => ∑' k : ℕ, BurstBlock.source A ν q k t X

@[fun_prop] theorem contDiff_field (hν : 0 ≤ ν) : ContDiff ℝ ∞ (uncurry (field A ν)) :=
  TimeBlocks.contDiff_total (fieldFamily A ν hν)

@[fun_prop] theorem contDiff_source (hν : 0 ≤ ν) (q : ℕ) : ContDiff ℝ ∞ (uncurry (source A ν q)) :=
  TimeBlocks.contDiff_total (sourceFamily A ν hν q)

theorem field_periodic (hν : 0 ≤ ν) (t : ℝ) : FactorsThrough (field A ν t) PeriodicSpace.cover :=
  TimeBlocks.periodic (fieldFamily A ν hν) (BurstBlock.field_periodic A ν) t

theorem source_periodic (hν : 0 ≤ ν) (q : ℕ) (t : ℝ) :
    FactorsThrough (source A ν q t) PeriodicSpace.cover :=
  TimeBlocks.periodic (sourceFamily A ν hν q) (fun _ t => periodic_extend _ t) t

def driftData (hν : 0 ≤ ν) (i : Fin 2) : PeriodicMild.PeriodicData where
  scalar := fun t X => field A ν t X i
  smooth := (contDiff_apply ℝ ℝ i).comp (contDiff_field A ν hν)
  periodic := fun t _ _ h => congrFun (field_periodic A ν hν t h) i

def sourceData (hν : 0 ≤ ν) (q : ℕ) : PeriodicMild.PeriodicData where
  scalar := source A ν q
  smooth := contDiff_source A ν hν q
  periodic := source_periodic A ν hν q

def scalar (hν : 0 < ν) (q : ℕ) : ScalarField 2 :=
  PeriodicMild.scalar hν (driftData A ν hν.le) (sourceData A ν hν.le q)

end VelocityDetection.BurstTotal
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_BurstTotalReferenceSum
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

def referenceSum (L : ℕ) : ScalarField 2 := fun t X =>
  ∑ k ∈ Finset.range L, BurstBlock.reference A ν tr k t X

def barrierSum (L : ℕ) (t : ℝ) : ℝ := ∑ k ∈ Finset.range L, barrier A ν k t

def velocity (hν : 0 < ν) (q : ℕ) : VectorField 3 :=
  liftVelocity (field A ν) (scalar A ν hν q)

end VelocityDetection.BurstTotal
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
open ChartRouting BurstSchedule Periodization SpatialCalculus JointCalculus
variable (A : RoutingData) (ν : ℝ)

def force (q : ℕ) : VectorField 3 := fun t X =>
  lift (residual ν (uncurry (field A ν))) (uncurry (source A ν q)) (t,X)

@[fun_prop] theorem contDiff_force (hν : 0 ≤ ν) (q : ℕ) :
    ContDiff ℝ ∞ (uncurry (force A ν q)) :=
  contDiff_lift (contDiff_residual ν (contDiff_field A ν hν)) (contDiff_source A ν hν q)

end VelocityDetection.BurstTotal
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_ExpressionAlgebra
attribute [-instance] _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets _root_.OAI.VelocityDetection.TailSpace.instCompleteSpaceSubtypeProdZeroAtInftyContinuousMapCoordRealAEEqFunVolumeMemAddSubgroupLpOfNatENNRealSubmoduleCompatible
attribute [-simp] _root_.OAI.VelocityDetection.HeatKernels.integral_kernel _root_.OAI.VelocityDetection.HeatKernels.integral_normal _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.History.config_activeOf _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.Prelude.applyRule_embed _root_.OAI.VelocityDetection.Prelude.table_cast _root_.OAI.VelocityDetection.Prelude.table_last _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.entry_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.TailSpace.Jets.glue_value _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_add _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.heat_zero _root_.OAI.VelocityDetection.TailSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.TailSpace.Jets.norm_translate _root_.OAI.VelocityDetection.TailSpace.Jets.productL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrictL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_entry _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_product _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_restrict _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_add _root_.OAI.VelocityDetection.TailSpace.Jets.translate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.translate_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_zero _root_.OAI.VelocityDetection.TailSpace.Jets.value_add _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSupportedCurve _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.TailSpace.Jets.value_product _root_.OAI.VelocityDetection.TailSpace.Jets.value_smul _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.TailSpace.mul_apply _root_.OAI.VelocityDetection.TailSpace.norm_translate _root_.OAI.VelocityDetection.TailSpace.ofCompact_apply _root_.OAI.VelocityDetection.TailSpace.toC0_apply _root_.OAI.VelocityDetection.TailSpace.toL1_apply _root_.OAI.VelocityDetection.TailSpace.translate_add _root_.OAI.VelocityDetection.TailSpace.translate_apply _root_.OAI.VelocityDetection.TailSpace.translate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.Effective.Recipe
open Set Function Filter
open scoped Topology BigOperators
open _root_.OAI.VelocityDetection.Effective.Expr
variable {n : ℕ}

@[simp] theorem eval_window (a : Expr n) (x) :
    (window a).eval x = TranslationGates.window (a.eval x) := by
  simp [window,TranslationGates.window]

@[simp] theorem eval_theta (a T : Expr n) (j : ℕ) (t : Expr n) (x) :
    (theta a T j t).eval x = CenterPaths.theta (a.eval x) (T.eval x) j (t.eval x) := by
  simp [theta,CenterPaths.theta,CenterPaths.ramp]

@[simp] theorem eval_center (a T S S' σ : Expr n) (k l : ℕ) (t : Expr n) (x) (i) :
    (center a T S S' σ k l t i).eval x =
      CenterPaths.center (a.eval x) (T.eval x) (S.eval x) (S'.eval x) (σ.eval x) k l (t.eval x) i := by
  fin_cases i <;> simp [center,CenterPaths.center,CenterPaths.privateRow]

@[simp] theorem eval_packet (R : Expr n) (X : Fin 2 → Expr n) (x) :
    (packet R X).eval x = SmoothBump.packet (R.eval x) (fun i => (X i).eval x) := by
  simp [packet,SmoothBump.packet,SmoothBump.profile]

end VelocityDetection.Effective.Recipe
end

noncomputable section
namespace VelocityDetection.Effective.ArrayRecipe
open Set Function
open scoped BigOperators Topology
open _root_.OAI.VelocityDetection.Effective.Expr Stacks
variable {N b : ℕ} (hN : 0 < N) (hb : 0 < b)
  (table : Fin N → Fin b → Option (Rule (Fin N) b)) (m : ℕ)

@[simp] theorem eval_radius (n : ℕ) (x : Fin 5 → ℝ) :
    (radius N b m n).eval x = Expanding.radius (x 0) (HistoryRouting.K N b m) (HistoryRouting.D N b) n := by
  simp [radius,HistoryRouting.K,HistoryRouting.D,K,D,Expanding.radius,Expanding.initialRadius,
    Expanding.lambda] <;> ring

@[simp] theorem eval_spacing (n : ℕ) (x : Fin 5 → ℝ) :
    (spacing N b m n).eval x = Expanding.spacing (x 0) (HistoryRouting.K N b m) (HistoryRouting.D N b) n := by
  simp [spacing,Expanding.spacing]

@[simp] theorem eval_duration (n : ℕ) (x : Fin 5 → ℝ) :
    (duration N b m n).eval x = Expanding.duration (x 0) (HistoryRouting.K N b m) (HistoryRouting.D N b) n := by
  simp [duration,Expanding.duration,Expanding.count,HistoryRouting.K,HistoryRouting.D,K,D]

@[simp] theorem eval_start (n : ℕ) (x : Fin 5 → ℝ) :
    (start N b m n).eval x = Expanding.startTime (x 0) (HistoryRouting.K N b m) (HistoryRouting.D N b) n := by
  induction n with
  | zero => simp [start,Expanding.startTime]
  | succ n ih => simp [start,Expanding.startTime,ih]

@[simp] theorem valid_radius (n : ℕ) (x : Fin 5 → ℝ) : (radius N b m n).Valid x := by simp [radius]

@[simp] theorem valid_spacing (n : ℕ) (x : Fin 5 → ℝ) : (spacing N b m n).Valid x := by simp [spacing]

@[simp] theorem valid_duration (n : ℕ) (x : Fin 5 → ℝ) : (duration N b m n).Valid x := by simp [duration]

@[simp] theorem valid_start (n : ℕ) (x : Fin 5 → ℝ) : (start N b m n).Valid x := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨ih,valid_duration _ _ _⟩

@[simp] theorem eval_path (n : ℕ) (c : Instruction hb table m n) (x : Fin 5 → ℝ) (i) :
    (path hb table m n c i).eval x = RoutingArray.path (HistoryRouting.data hN hb table m) (x 0) n c (x 1) i := by
  simp [path,RoutingArray.path,HistoryRouting.data]

end VelocityDetection.Effective.ArrayRecipe
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_ChartExpressions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.Effective.ChartRecipe
open Set Function ArrayRecipe
open scoped BigOperators Topology
open VelocityDetection.Effective.Expr
variable {N b : ℕ} (hN : 0 < N) (hb : 0 < b)
  (table : Fin N → Fin b → Option (Stacks.Rule (Fin N) b)) (m : ℕ)

@[simp] theorem cast_scale (P : ℕ) :
    (scale N b m P : ℝ) = ChartRouting.scale (HistoryRouting.data hN hb table m) P := by
  simp [scale,ChartRouting.scale,HistoryRouting.data,Expanding.count,K,D,HistoryRouting.K,HistoryRouting.D]

@[simp] theorem cast_radius (P : ℕ) :
    (radius N b m P : ℝ) = ChartRouting.radius (HistoryRouting.data hN hb table m) P := by
  simp [radius,cast_scale hN hb table,ChartRouting.radius]

@[simp] theorem cast_targetHeight (P n : ℕ) (c : Instruction hb table m n) :
    (targetHeight hb table m P n c : ℝ) =
      ChartRouting.targetHeight (HistoryRouting.data hN hb table m) P n c := by
  have hh : (ArrayRecipe.sign hb table (History.target hb table c):ℚ) = 1 ↔
      HistoryRouting.sign hb table (History.target hb table c) = 1 := by
    rw [← ArrayRecipe.eval_sign]
    simpa only [Rat.cast_one] using (Rat.cast_inj (α := ℝ)
      (p := ArrayRecipe.sign hb table (History.target hb table c)) (q := 1)).symm
  unfold targetHeight ChartRouting.targetHeight
  change ((if ArrayRecipe.sign hb table (History.target hb table c) = 1 then -(7/16) else
    -scale N b m P : ℚ) : ℝ) =
    if HistoryRouting.sign hb table (History.target hb table c) = 1 then -(7/16) else
      -ChartRouting.scale (HistoryRouting.data hN hb table m) P
  by_cases hs : HistoryRouting.sign hb table (History.target hb table c) = 1
  · simp [hh.mpr hs,hs]
  · simp [mt hh.mp hs,hs,cast_scale hN hb table]

@[simp] theorem eval_path (P n : ℕ) (c : Instruction hb table m n) (x : Fin 5 → ℝ) (i) :
    (path hb table m P n c i).eval x = ChartRouting.path (HistoryRouting.data hN hb table m) P n c (x 1) i := by
  simp only [path,eval_add,eval_rat,Recipe.eval_center,eval_lit1,eval_var,Rat.cast_natCast,Rat.cast_div,
    cast_scale hN hb table,cast_targetHeight hN hb table,ChartRouting.path,Pi.add_apply,HistoryRouting.data]
  congr 1
  fin_cases i <;> (first | (simp [ChartRouting.origin]; all_goals first | (norm_num [ChartRouting.origin]; done) | rfl | decide) | (norm_num [ChartRouting.origin]; done) | norm_num [ChartRouting.origin])

@[simp] theorem eval_duration (k : ℕ) (x : Fin 5 → ℝ) :
    (duration N b m SmoothBump.bound k).eval x = BurstSchedule.duration (HistoryRouting.data hN hb table m) (x 0) k := by
  simp [duration,BurstSchedule.duration,BurstSchedule.error,BurstSchedule.lapBound,cast_radius hN hb table]

@[simp] theorem eval_localTime (k : ℕ) (x : Fin 5 → ℝ) :
    (localTime N b m SmoothBump.bound k).eval x = BurstSchedule.localTime (HistoryRouting.data hN hb table m) (x 0) k (x 1) := by
  simp [localTime,BurstSchedule.localTime,eval_duration hN hb table]

@[simp] theorem eval_weight (k : ℕ) (x : Fin 5 → ℝ) :
    (weight N b m SmoothBump.bound k).eval x = BurstSchedule.weight (HistoryRouting.data hN hb table m) (x 0) k (x 1) := by
  simp [weight,BurstSchedule.weight,BurstSchedule.amplitude,eval_localTime hN hb table]

@[simp] theorem eval_clock (k : ℕ) (x : Fin 5 → ℝ) :
    (clock N b m SmoothBump.bound k).eval x = BurstSchedule.clock (HistoryRouting.data hN hb table m) (x 0) k (x 1) := by
  simp [clock,BurstSchedule.clock,BurstSchedule.phase,eval_localTime hN hb table]

@[simp] theorem eval_initial (P q : ℕ) (x : Fin 5 → ℝ) (i) :
    (initial N b m P q i).eval x = BurstBlock.initial (HistoryRouting.data hN hb table m) P q i := by
  fin_cases i <;> simp [initial,BurstBlock.initial,ChartRouting.origin,cast_scale hN hb table,sub_eq_add_neg]

end VelocityDetection.Effective.ChartRecipe
end

noncomputable section
namespace VelocityDetection.Effective
open Set Filter Function
open scoped Topology BigOperators ContDiff
open VelocityDetection.Effective.Expr ArrayRecipe JointCalculus

noncomputable def direction (j : Fin 3) : ℝ × Coord 2 :=
  ![(1,0),(0,Pi.single 0 1),(0,Pi.single 1 1)] j

noncomputable def point (x : Fin 5 → ℝ) : ℝ × Coord 2 := (x 1,![x 2,x 3])

noncomputable def pull (f : ℝ → (ℝ × Coord 2) → ℝ) (x : Fin 5 → ℝ) : ℝ := f (x 0) (point x)

end VelocityDetection.Effective
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_TorusClass
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.TorusClass
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators

abbrev Vect := Coord 3

abbrev div (v : Space → Vect) (x : Space) : ℝ := ∑ i, D i (fun y => v y i) x

abbrev energy (e : Space → Vect) : ℝ := ∫ x, ∑ i, (e x i)^2 ∂measure

abbrev work (e g : Space → Vect) : ℝ := ∫ x, ∑ i, e x i * g x i ∂measure

structure SliceH2 (v : Space → Vect) : Prop where
  smooth : ∀ i, ContDiff ℝ 2 (fun x => v x i)
  per : ∀ i, periodic (fun x => v x i)
  square_integrable : ∀ i, MemLp (fun x => v x i) 2 measure
  derivative_square_integrable : ∀ i k, MemLp (D k (fun x => v x i)) 2 measure
  second_square_integrable : ∀ i k l, MemLp (D l (D k (fun x => v x i))) 2 measure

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

structure EnergyRegularOn (u du : ℝ → Space → Vect) (p : ℝ → Space → ℝ)
    (T : ℝ) : Prop where
  space : ∀ t ∈ Icc 0 T, SliceH2 (u t)
  pressure : ∀ t ∈ Icc 0 T, PressureH1 (p t)
  pressure_mean : ∀ t ∈ Icc 0 T, (∫ x, p t x ∂measure) = 0
  pointwise_time : ∀ t ∈ Icc 0 T, ∀ x i,
    HasDerivWithinAt (fun s => u s x i) (du t x i) (Icc 0 T) t
  joint : ∀ i, ContinuousOn (fun y : ℝ × Space => u y.1 y.2 i) (Icc 0 T ×ˢ univ)
  derivative_joint : ∀ i, ContinuousOn (fun y : ℝ × Space => du y.1 y.2 i) (Icc 0 T ×ˢ univ)
  bounded : ∃ B : ℝ, 0 ≤ B ∧
    (∀ t ∈ Icc 0 T, ∀ x i, |u t x i| ≤ B) ∧
    (∀ t ∈ Icc 0 T, ∀ x i k, |D k (fun y => u t y i) x| ≤ B)

def solvesOn (ν : ℝ) (f u du : ℝ → Space → Vect) (p : ℝ → Space → ℝ)
    (T : ℝ) : Prop :=
  (∀ t ∈ Icc 0 T, ∀ x, div (u t) x = 0) ∧
  (∀ t ∈ Icc 0 T, ∀ x i,
    du t x i + (∑ k, u t x k * D k (fun y => u t y i) x) =
      -D i (p t) x + ν * lap (fun y => u t y i) x + f t x i)

end VelocityDetection.TorusClass
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_MachineTorus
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

def data (M : TM0.Machine (Fin b) (Fin N)) (w : List (Fin b)) : RoutingData :=
  MachineCylinder.data M w

def force (ν : ℝ) (M : TM0.Machine (Fin b) (Fin N)) (w : List (Fin b)) : VectorField 3 :=
  BurstTotal.force (data M w) ν (initialAddress (N := N) w)

def velocity (ν : ℝ) (hν : 0 < ν) (M : TM0.Machine (Fin b) (Fin N))
    (w : List (Fin b)) : VectorField 3 :=
  BurstTotal.velocity (data M w) ν hν (initialAddress (N := N) w)

def correctnessTrace (M : TM0.Machine (Fin b) (Fin N)) (w : List (Fin b)) :
    RoutingArray.Trace (data M w) :=
  HistoryRouting.trace (by omega : 0 < N+1) (NeZero.pos b) (MachineHistory.table M)
    w.length (MachineHistory.initial w) (MachineHistory.initial_fits (NeZero.pos b) w)

@[simp] theorem trace_initial (M : TM0.Machine (Fin b) (Fin N)) (w : List (Fin b)) :
    (correctnessTrace M w).address 0 = initialAddress (N := N) w := rfl

end VelocityDetection.MachineTorus
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_ForceExpressions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.Effective.ArrayRecipe
open Set Filter Function Turing
open scoped Topology BigOperators ContDiff
open VelocityDetection.Effective.Expr ArrayRecipe JointCalculus

@[simp] theorem eval_initialCode (N b m q : ℕ) (x : Fin 5 → ℝ) (i) :
    (initialCode N b m q i).eval x =
      ![Expanding.spacing (x 0) (HistoryRouting.K N b m) (HistoryRouting.D N b) 0*q,
        -Expanding.spacing (x 0) (HistoryRouting.K N b m) (HistoryRouting.D N b) 0] i := by
  fin_cases i <;> simp [initialCode]

end VelocityDetection.Effective.ArrayRecipe
end

noncomputable section
namespace VelocityDetection.Effective.MachineRecipe
open Set Filter Function Turing
open scoped Topology BigOperators ContDiff
open VelocityDetection.Effective.Expr ArrayRecipe JointCalculus
variable {b N : ℕ} [NeZero b] [NeZero N]

noncomputable def analyticField (d : Domain) (ν : ℝ) (M : TM0.Machine (Fin b) (Fin N))
    (w : List (Fin b)) : VectorField 2 := match d with
  | .torus => BurstTotal.field (MachineTorus.data M w) ν
  | .cylinder => RoutingArray.field (MachineCylinder.data M w) ν

noncomputable def analyticForce (d : Domain) (ν : ℝ) (M : TM0.Machine (Fin b) (Fin N))
    (w : List (Fin b)) : VectorField 3 := match d with
  | .torus => MachineTorus.force ν M w
  | .cylinder => MachineCylinder.force ν M w

end VelocityDetection.Effective.MachineRecipe
end

end OAI
end


