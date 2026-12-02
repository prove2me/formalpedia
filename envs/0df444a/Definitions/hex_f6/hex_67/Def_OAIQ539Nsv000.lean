-- Prove2me | Definitions.hex_f6.hex_67.Def_OAIQ539Nsv000
-- name    : OAIQ539Nsv000
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-01T09:41:08.972819+00:00
-- url     : https://prove2.me/theorems/f6679298-9cc4-55dc-a6f1-9d55ff4ae27d
-- title:
--   Definitions bundle OAIQ539Nsv000 of the split of OpenAI, Velocity-Field Detection of Computation in Forced Navier-Stokes Flows
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.VelocityDetection.main_result`, carved from OpenAI's openai/math development (OpenAI, *Velocity-Field Detection of Computation in Forced Navier-Stokes Flows*, OpenAI Math Release, September 27, 2026, result family 376, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 585 declarations of OpenAI's Lean: 169 definitions, 4 inductive types or structures, 10 instances and 402 theorems. The definitions and types are `OAI.VelocityDetection.BurstBlock.center`, `OAI.VelocityDetection.BurstBlock.field`, `OAI.VelocityDetection.BurstBlock.initial`, `OAI.VelocityDetection.BurstBlock.rawField`, `OAI.VelocityDetection.BurstBlock.rawPacket`, `OAI.VelocityDetection.BurstBlock.rawReference`, `OAI.VelocityDetection.BurstBlock.rawSource`, `OAI.VelocityDetection.BurstBlock.reference`, `OAI.VelocityDetection.BurstBlock.source`, `OAI.VelocityDetection.BurstSchedule.amplitude`, `OAI.VelocityDetection.BurstSchedule.barrier`, `OAI.VelocityDetection.BurstSchedule.clock`, `OAI.VelocityDetection.BurstSchedule.duration`, `OAI.VelocityDetection.BurstSchedule.error`, `OAI.VelocityDetection.BurstSchedule.lapBound`, `OAI.VelocityDetection.BurstSchedule.localTime`, `OAI.VelocityDetection.BurstSchedule.phase`, `OAI.VelocityDetection.BurstSchedule.weight`, `OAI.VelocityDetection.CenterPaths.gate`, `OAI.VelocityDetection.CenterPaths.signedCenter`, `OAI.VelocityDetection.ChartRouting.chartSet`, `OAI.VelocityDetection.ChartRouting.finiteField`, `OAI.VelocityDetection.ChartRouting.origin`, `OAI.VelocityDetection.ChartRouting.path`, `OAI.VelocityDetection.ChartRouting.periodicPrefix`, `OAI.VelocityDetection.ChartRouting.radius`, `OAI.VelocityDetection.ChartRouting.scale`, `OAI.VelocityDetection.ChartRouting.stage`, `OAI.VelocityDetection.ChartRouting.targetHeight`, `OAI.VelocityDetection.ChartTrace.height`, `OAI.VelocityDetection.ChartTrace.route`, `OAI.VelocityDetection.ChartTrace.segment`, `OAI.VelocityDetection.ChartTrace.vertex`, `OAI.VelocityDetection.Cutoff.joinAt`, `OAI.VelocityDetection.Cutoff.polynomial`, `OAI.VelocityDetection.Cutoff.step`, `OAI.VelocityDetection.Cylinder.horizontalD`, `OAI.VelocityDetection.Cylinder.lap`, `OAI.VelocityDetection.Cylinder.split`, `OAI.VelocityDetection.Expanding.count` and 133 more.
--
--   **Sources.** They come from these modules of lean/OAI/MathematicalPhysics, in whole or in part: `NavierStokes_VelocityDetection_BurstBlock`, `NavierStokes_VelocityDetection_BurstSchedule`, `NavierStokes_VelocityDetection_BurstTotal`, `NavierStokes_VelocityDetection_CenterPaths`, `NavierStokes_VelocityDetection_CenterPathsSignedCenter`, `NavierStokes_VelocityDetection_ChartRouting`, `NavierStokes_VelocityDetection_ChartTrace`, `NavierStokes_VelocityDetection_CompactTails`, `NavierStokes_VelocityDetection_Cutoff`, `NavierStokes_VelocityDetection_Cylinder`, `NavierStokes_VelocityDetection_CylinderDLift`, `NavierStokes_VelocityDetection_CylinderEnergy`, `NavierStokes_VelocityDetection_CylinderUniqueness`, `NavierStokes_VelocityDetection_Expanding`, `NavierStokes_VelocityDetection_HeatKernels`, `NavierStokes_VelocityDetection_HeatKernelsContDiffKernel`, `NavierStokes_VelocityDetection_HeatKernelsIntegrableOnInvSqrt`, `NavierStokes_VelocityDetection_HeatKernelsNormalTwoNeg`, `NavierStokes_VelocityDetection_JointCalculus`, `NavierStokes_VelocityDetection_JointCalculusHorizontalLinear`, `NavierStokes_VelocityDetection_MildScalar`, `NavierStokes_VelocityDetection_MildScalarGlobalJetsClamp`, `NavierStokes_VelocityDetection_MildScalarMild`, `NavierStokes_VelocityDetection_MildScalarSupportedData`, `NavierStokes_VelocityDetection_Model`, `NavierStokes_VelocityDetection_Observation`, `NavierStokes_VelocityDetection_PeriodicHeat`, `NavierStokes_VelocityDetection_PeriodicJets`, `NavierStokes_VelocityDetection_PeriodicJetsCalculus`, `NavierStokes_VelocityDetection_PeriodicMild`, `NavierStokes_VelocityDetection_PeriodicSpace`, `NavierStokes_VelocityDetection_PeriodicSpaceOfPeriodicCurve`, `NavierStokes_VelocityDetection_PeriodicSpaceRestrictLApply`, `NavierStokes_VelocityDetection_PeriodicSpaceRestrictRestrict`, `NavierStokes_VelocityDetection_Periodization`, `NavierStokes_VelocityDetection_RoutingArray`, `NavierStokes_VelocityDetection_RoutingArrayTrace`, `NavierStokes_VelocityDetection_RoutingData`, `NavierStokes_VelocityDetection_RoutingSupport`, `NavierStokes_VelocityDetection_SmoothBump`, `NavierStokes_VelocityDetection_SmoothProfiles`, `NavierStokes_VelocityDetection_SmoothProfilesLocalSupportImpulse`, `NavierStokes_VelocityDetection_SpatialCalculus`, `NavierStokes_VelocityDetection_SpatialCalculusPartialDComm`, `NavierStokes_VelocityDetection_SpatialDTranslate`, `NavierStokes_VelocityDetection_StageCounts`, `NavierStokes_VelocityDetection_TailCompleteness`, `NavierStokes_VelocityDetection_TailConvolution`, `NavierStokes_VelocityDetection_TailDifferentiability`, `NavierStokes_VelocityDetection_TailJets`, `NavierStokes_VelocityDetection_TailSpaceContDiffPartialDInfty`, `NavierStokes_VelocityDetection_TailSpaceConvolveRescale`, `NavierStokes_VelocityDetection_TailSpaceHeatExtension`, `NavierStokes_VelocityDetection_TailSpaceIntegrableCompatible`, `NavierStokes_VelocityDetection_TailSpaceRestrictRestrict`, `NavierStokes_VelocityDetection_TailSpaceToC0`, `NavierStokes_VelocityDetection_TimeBlocks`, `NavierStokes_VelocityDetection_TranslationGates`, `NavierStokes_VelocityDetection_UniformDerivatives`, `NavierStokes_VelocityDetection_WeakVolterra`.
--
--   **Imports.** It imports the published bundles `Def_NavierStokesVelocity` and `Def_VelocityDetectionPrograms`.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ539Nsv002`.
-- source:
--   OpenAI, Velocity-Field Detection of Computation in Forced Navier-Stokes Flows, OpenAI Math Release, September 27, 2026, https://github.com/openai/math (result family 376; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Velocity-Field-Detection-of-Computation-in-Forced-Navier-Stokes-Flows-September-27-2026/manuscript.pdf; Apache License 2.0); definitions carved from lean/OAI/MathematicalPhysics at commit 3344da5

import Mathlib
import Definitions.hex_94.hex_e7.Def_NavierStokesVelocity
import Definitions.hex_a6.hex_bc.Def_VelocityDetectionPrograms

section
-- module Solutions.OAIQ539NSV.Compat
namespace OAI

/-! Compatibility with the newer Lean core OpenAI's code was written against: lemmas it uses by
names this environment (Lean 4.33.1, Mathlib 0df444a) does not have yet. Each is the
corresponding `if_pos` / `if_neg` / `dif_pos` / `dif_neg`. The `dite` forms are stated as
`dite p a b`, not with the `if hp : p then …` notation: its eta-expanded lambdas form is a higher-order pattern
that `rw` cannot find (DepthThree, PeriodicTiling 2026-10-25). -/
section OAICompat434
section OAIVecLookup
variable {α : Type _}
@[simp] theorem vecCons3_one (a b c : α) : (![a, b, c] : Fin 3 → α) 1 = b := rfl
@[simp] theorem vecCons3_two (a b c : α) : (![a, b, c] : Fin 3 → α) 2 = c := rfl
@[simp] theorem vecCons4_one (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 1 = b := rfl
@[simp] theorem vecCons4_two (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 2 = c := rfl
@[simp] theorem vecCons4_three (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 3 = d := rfl
end OAIVecLookup
section OAIVecTail
variable {α : Type _}
@[simp] theorem vecConsTail1_1 (x : α) (f : Fin 1 → α) : (Matrix.vecCons x f : Fin 2 → α) 1 = f 0 := rfl
@[simp] theorem vecConsTail2_1 (x : α) (f : Fin 2 → α) : (Matrix.vecCons x f : Fin 3 → α) 1 = f 0 := rfl
@[simp] theorem vecConsTail2_2 (x : α) (f : Fin 2 → α) : (Matrix.vecCons x f : Fin 3 → α) 2 = f 1 := rfl
@[simp] theorem vecConsTail3_1 (x : α) (f : Fin 3 → α) : (Matrix.vecCons x f : Fin 4 → α) 1 = f 0 := rfl
@[simp] theorem vecConsTail3_2 (x : α) (f : Fin 3 → α) : (Matrix.vecCons x f : Fin 4 → α) 2 = f 1 := rfl
@[simp] theorem vecConsTail3_3 (x : α) (f : Fin 3 → α) : (Matrix.vecCons x f : Fin 4 → α) 3 = f 2 := rfl
@[simp] theorem vecConsTail4_1 (x : α) (f : Fin 4 → α) : (Matrix.vecCons x f : Fin 5 → α) 1 = f 0 := rfl
@[simp] theorem vecConsTail4_2 (x : α) (f : Fin 4 → α) : (Matrix.vecCons x f : Fin 5 → α) 2 = f 1 := rfl
@[simp] theorem vecConsTail4_3 (x : α) (f : Fin 4 → α) : (Matrix.vecCons x f : Fin 5 → α) 3 = f 2 := rfl
@[simp] theorem vecConsTail4_4 (x : α) (f : Fin 4 → α) : (Matrix.vecCons x f : Fin 5 → α) 4 = f 3 := rfl
end OAIVecTail
@[simp] theorem fin3_mk_0 (h : 0 < 3) : (⟨0, h⟩ : Fin 3) = 0 := rfl
@[simp] theorem fin3_mk_1 (h : 1 < 3) : (⟨1, h⟩ : Fin 3) = 1 := rfl
@[simp] theorem fin3_mk_2 (h : 2 < 3) : (⟨2, h⟩ : Fin 3) = 2 := rfl
@[simp] theorem fin4_mk_0 (h : 0 < 4) : (⟨0, h⟩ : Fin 4) = 0 := rfl
@[simp] theorem fin4_mk_1 (h : 1 < 4) : (⟨1, h⟩ : Fin 4) = 1 := rfl
@[simp] theorem fin4_mk_2 (h : 2 < 4) : (⟨2, h⟩ : Fin 4) = 2 := rfl
@[simp] theorem fin4_mk_3 (h : 3 < 4) : (⟨3, h⟩ : Fin 4) = 3 := rfl
@[simp] theorem fin5_mk_0 (h : 0 < 5) : (⟨0, h⟩ : Fin 5) = 0 := rfl
@[simp] theorem fin5_mk_1 (h : 1 < 5) : (⟨1, h⟩ : Fin 5) = 1 := rfl
@[simp] theorem fin5_mk_2 (h : 2 < 5) : (⟨2, h⟩ : Fin 5) = 2 := rfl
@[simp] theorem fin5_mk_3 (h : 3 < 5) : (⟨3, h⟩ : Fin 5) = 3 := rfl
@[simp] theorem fin5_mk_4 (h : 4 < 5) : (⟨4, h⟩ : Fin 5) = 4 := rfl
@[simp] theorem fin3_lit_0_2 : ((0 : Fin 3) = 2) ↔ False := by decide
@[simp] theorem fin3_lit_1_2 : ((1 : Fin 3) = 2) ↔ False := by decide
/-- Mathlib d13f23b's `MeasurableSpace (Matrix m n α)` (Mathlib/Analysis/Matrix/MeasurableSpace.lean): the product structure
(InvariantIsing, q251). Explicitly named: the platform's `Def_InvariantIsing` declares an anonymous copy of the same
instance. -/
instance _root_.Matrix.compatMeasurableSpace {m n α : Type*} [MeasurableSpace α] :
    MeasurableSpace (Matrix m n α) :=
  inferInstanceAs <| MeasurableSpace (m → n → α)
/-- Mathlib d13f23b's `BorelSpace (Matrix m n α)` (Mathlib/Analysis/Matrix/MeasurableSpace.lean; InvariantIsing, q258). -/
instance _root_.Matrix.compatBorelSpace {m n α : Type*} [Countable m] [Countable n] [MeasurableSpace α]
    [TopologicalSpace α] [SecondCountableTopology α] [BorelSpace α] : BorelSpace (Matrix m n α) :=
  inferInstanceAs <| BorelSpace (m → n → α)
end OAICompat434

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_Model
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection
open scoped BigOperators Topology ContDiff
open Set Function Filter

def liftScalar (q : ScalarField 2) : ScalarField 3 :=
  fun t x => q t (horizontal x)

def liftVelocity (a : VectorField 2) (w : ScalarField 2) : VectorField 3 :=
  fun t x => ![a t (horizontal x) 0, a t (horizontal x) 1, w t (horizontal x)]

@[simp] theorem horizontal_update_zero (x : Coord 3) (s : ℝ) :
    horizontal (Function.update x 0 s) = Function.update (horizontal x) 0 s := by
  ext i
  fin_cases i <;> simp [horizontal]

@[simp] theorem horizontal_update_one (x : Coord 3) (s : ℝ) :
    horizontal (Function.update x 1 s) = Function.update (horizontal x) 1 s := by
  ext i
  fin_cases i <;> simp [horizontal]

@[simp] theorem horizontal_update_two (x : Coord 3) (s : ℝ) :
    horizontal (Function.update x 2 s) = horizontal x := by
  ext i
  fin_cases i <;> simp [horizontal]

@[simp] theorem spatialD_lift_zero (q : ScalarField 2) :
    spatialD 0 (liftScalar q) = liftScalar (spatialD 0 q) := by
  funext t x
  simp only [spatialD, liftScalar, horizontal_update_zero]
  rfl

@[simp] theorem spatialD_lift_one (q : ScalarField 2) :
    spatialD 1 (liftScalar q) = liftScalar (spatialD 1 q) := by
  funext t x
  simp only [spatialD, liftScalar, horizontal_update_one]
  rfl

@[simp] theorem spatialD_lift_two (q : ScalarField 2) :
    spatialD 2 (liftScalar q) = 0 := by
  funext t x
  simp [spatialD, liftScalar]

@[simp] theorem spatialD_zero {n : ℕ} (i : Fin n) :
    spatialD i (0 : ScalarField n) = 0 := by
  funext t x
  simp [spatialD]

@[simp] theorem timeD_lift (q : ScalarField 2) :
    timeD (liftScalar q) = liftScalar (timeD q) := rfl

@[simp] theorem laplacian_lift (q : ScalarField 2) :
    laplacian (liftScalar q) = liftScalar (laplacian q) := by
  funext t x
  simp [laplacian, Fin.sum_univ_three, Fin.sum_univ_two, liftScalar]

@[simp] theorem advection_lift (a : VectorField 2) (w q : ScalarField 2) :
    advection (liftVelocity a w) (liftScalar q) = liftScalar (advection a q) := by
  funext t x
  simp [advection, Fin.sum_univ_three, Fin.sum_univ_two, liftVelocity, liftScalar]

@[simp] theorem divergence_lift (a : VectorField 2) (w : ScalarField 2) :
    divergence (liftVelocity a w) = liftScalar (divergence a) := by
  funext t x
  simp only [divergence, Fin.sum_univ_three, liftVelocity,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  change spatialD 0 (liftScalar (fun s y => a s y 0)) t x +
      spatialD 1 (liftScalar (fun s y => a s y 1)) t x +
      spatialD 2 (liftScalar w) t x = _
  simp [liftScalar, divergence, Fin.sum_univ_two]

end VelocityDetection
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_SmoothProfiles
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.SmoothProfiles
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff

def pulse : ℝ → ℝ := deriv step

@[fun_prop] theorem contDiff_pulse : ContDiff ℝ ∞ pulse :=
  (contDiff_infty_iff_deriv.mp Real.smoothTransition.contDiff).2

theorem differentiable_step : Differentiable ℝ step :=
  (contDiff_infty_iff_deriv.mp Real.smoothTransition.contDiff).1

theorem pulse_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) : pulse t = 0 := by
  have hd : Differentiable ℝ step := differentiable_step
  rw [pulse, ← (hd t).derivWithin (uniqueDiffWithinAt_Iic t)]
  calc
    derivWithin step (Iic t) t = derivWithin (fun _ : ℝ => (0 : ℝ)) (Iic t) t :=
      derivWithin_congr (fun x hx => Real.smoothTransition.zero_of_nonpos (hx.trans ht))
        (Real.smoothTransition.zero_of_nonpos ht)
    _ = 0 := by simp

theorem pulse_zero_of_one_le {t : ℝ} (ht : 1 ≤ t) : pulse t = 0 := by
  have hd : Differentiable ℝ step := differentiable_step
  rw [pulse, ← (hd t).derivWithin (uniqueDiffWithinAt_Ici t)]
  calc
    derivWithin step (Ici t) t = derivWithin (fun _ : ℝ => (1 : ℝ)) (Ici t) t :=
      derivWithin_congr (fun x hx => Real.smoothTransition.one_of_one_le (ht.trans hx))
        (Real.smoothTransition.one_of_one_le ht)
    _ = 0 := by simp

theorem support_pulse : support pulse ⊆ Ioo 0 1 := by
  intro t ht
  exact ⟨lt_of_not_ge (fun h => ht (pulse_zero_of_nonpos h)),
    lt_of_not_ge (fun h => ht (pulse_zero_of_one_le h))⟩

def spatialPulse (p X : Coord 2) : ℝ :=
  ∏ i : Fin 2, pulse (X i - p i + 1 / 2)

@[fun_prop] theorem contDiff_spatialPulse (p : Coord 2) :
    ContDiff ℝ ∞ (spatialPulse p) := by
  unfold spatialPulse
  fun_prop

theorem support_spatialPulse (p : Coord 2) :
    support (spatialPulse p) ⊆ Ioo (fun i => p i - 1 / 2) (fun i => p i + 1 / 2) := by
  intro X hX
  have hi (i : Fin 2) : X i - p i + 1 / 2 ∈ Ioo (0 : ℝ) 1 := by
    apply support_pulse
    exact Finset.prod_ne_zero_iff.mp hX i (Finset.mem_univ _)
  constructor
  · exact ⟨fun i => le_of_lt (by linarith [(hi i).1]), by
      intro h
      have hh := h 0
      linarith [(hi 0).1]⟩
  · exact ⟨fun i => le_of_lt (by linarith [(hi i).2]), by
      intro h
      have hh := h 0
      linarith [(hi 0).2]⟩

def impulse (p : Coord 2) : ScalarField 2 := fun t X => pulse t * spatialPulse p X

@[fun_prop] theorem contDiff_impulse (p : Coord 2) :
    ContDiff ℝ ∞ (uncurry (impulse p)) := by
  unfold impulse uncurry
  exact (contDiff_pulse.comp contDiff_fst).mul ((contDiff_spatialPulse p).comp contDiff_snd)

theorem compactSupport_impulse (p : Coord 2) : HasCompactSupport (uncurry (impulse p)) := by
  apply HasCompactSupport.of_support_subset_isCompact
    ((isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).prod
      (isCompact_Icc : IsCompact (Icc (fun i : Fin 2 => p i - 1 / 2)
        (fun i => p i + 1 / 2))))
  intro q hq
  have hq' : pulse q.1 ≠ 0 ∧ spatialPulse p q.2 ≠ 0 := mul_ne_zero_iff.mp hq
  exact ⟨Ioo_subset_Icc_self (support_pulse hq'.1),
    Ioo_subset_Icc_self (support_spatialPulse p hq'.2)⟩

end VelocityDetection.SmoothProfiles
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_SpatialDTranslate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection
open scoped BigOperators Topology ContDiff
open Set Function Filter

theorem spatialD_eq_fderiv {n : ℕ} (i : Fin n) {q : ScalarField n} (t : ℝ)
    (X : Coord n) (hq : DifferentiableAt ℝ (q t) X) :
    spatialD i q t X = fderiv ℝ (q t) X (Pi.single i 1) := by
  have hq' : DifferentiableAt ℝ (q t) (update X i (X i)) := by simpa using hq
  simpa [spatialD, Function.comp_def] using
    (hq'.hasFDerivAt.comp_hasDerivAt (X i) (hasDerivAt_update X i (X i))).deriv

end VelocityDetection
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_SpatialCalculus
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

abbrev partialD {n : ℕ} (i : Fin n) (f : Coord n → ℝ) : Coord n → ℝ :=
  spatialD i (fun _ => f) 0

theorem partialD_eq_fderiv {n : ℕ} (i : Fin n) {f : Coord n → ℝ}
    (hf : Differentiable ℝ f) (X : Coord n) :
    partialD i f X = fderiv ℝ f X (Pi.single i 1) := spatialD_eq_fderiv i 0 X (hf X)

theorem compactSupport_partialD {n : ℕ} (i : Fin n) {f : Coord n → ℝ}
    (hf : Differentiable ℝ f) (hfc : HasCompactSupport f) :
    HasCompactSupport (partialD i f) := by
  have heq : partialD i f = fun X => fderiv ℝ f X (Pi.single i 1) :=
    funext (partialD_eq_fderiv i hf)
  rw [heq]
  exact hfc.fderiv_apply ℝ _

theorem fderiv_apply_eq_sum {n : ℕ} {f : Coord n → ℝ}
    (hf : Differentiable ℝ f) (X v : Coord n) :
    fderiv ℝ f X v = ∑ i : Fin n, v i * partialD i f X := by
  have hv : v = ∑ i : Fin n, v i • Pi.single i (1 : ℝ) := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    simp [mul_ite]
  conv_lhs => rw [hv, map_sum]
  simp only [map_smul, smul_eq_mul, partialD_eq_fderiv _ hf]

end VelocityDetection.SpatialCalculus
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_SpatialCalculusPartialDComm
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

def rotatedGradient (ψ : Coord 2 → ℝ) (X : Coord 2) : Coord 2 :=
  ![partialD 1 ψ X, -partialD 0 ψ X]

end VelocityDetection.SpatialCalculus
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_TranslationGates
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

def windowD (s : ℝ) : ℝ :=
  pulse (s + 3) * step (3 - s) - step (s + 3) * pulse (3 - s)

@[fun_prop] theorem contDiff_window : ContDiff ℝ ∞ window := by
  unfold window
  exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

theorem hasDerivAt_window (s : ℝ) : HasDerivAt window (windowD s) s := by
  have h1 := (differentiable_step (s + 3)).hasDerivAt.comp s ((hasDerivAt_id s).add_const 3)
  have h2 := (differentiable_step (3 - s)).hasDerivAt.comp s ((hasDerivAt_id s).const_sub 3)
  change HasDerivAt (fun t : ℝ => step (t + 3) * step (3 - t)) _ s
  dsimp only [windowD, pulse]
  simpa only [comp_def, mul_one, mul_neg_one, mul_neg, sub_eq_add_neg, Pi.mul_def, id_eq]
    using h1.mul h2

theorem deriv_window : deriv window = windowD := funext (fun s => (hasDerivAt_window s).deriv)

@[fun_prop] theorem contDiff_windowD : ContDiff ℝ ∞ windowD := by
  rw [← deriv_window]
  exact (contDiff_infty_iff_deriv.mp contDiff_window).2

theorem window_zero_outside {s : ℝ} (hs : 3 ≤ |s|) : window s = 0 := by
  rcases le_abs.mp hs with hs | hs
  · simp [window, Real.smoothTransition.zero_of_nonpos (show 3 - s ≤ 0 by linarith)]
  · simp [window, Real.smoothTransition.zero_of_nonpos (show s + 3 ≤ 0 by linarith)]

theorem windowD_zero_outside {s : ℝ} (hs : 3 ≤ |s|) : windowD s = 0 := by
  rcases le_abs.mp hs with hs | hs
  · simp [windowD, Real.smoothTransition.zero_of_nonpos (show 3 - s ≤ 0 by linarith),
      pulse_zero_of_nonpos (show 3 - s ≤ 0 by linarith)]
  · simp [windowD, Real.smoothTransition.zero_of_nonpos (show s + 3 ≤ 0 by linarith),
      pulse_zero_of_nonpos (show s + 3 ≤ 0 by linarith)]

def potential (R : ℝ) (c G X : Coord 2) : ℝ :=
  (window ((X 0 - c 0) / R) * window ((X 1 - c 1) / R)) *
    (G 0 * (X 1 - c 1) - G 1 * (X 0 - c 0))

def field (R : ℝ) (c G : Coord 2) : Coord 2 → Coord 2 :=
  rotatedGradient (potential R c G)

@[fun_prop] theorem contDiff_potential (R : ℝ) (c G : Coord 2) :
    ContDiff ℝ ∞ (potential R c G) := by
  unfold potential
  fun_prop

theorem potential_partial_zero (R : ℝ) (c G X : Coord 2) :
    partialD 0 (potential R c G) X =
      (windowD ((X 0 - c 0) / R) / R * window ((X 1 - c 1) / R)) *
        (G 0 * (X 1 - c 1) - G 1 * (X 0 - c 0)) -
      (window ((X 0 - c 0) / R) * window ((X 1 - c 1) / R)) * G 1 := by
  have hW := (hasDerivAt_window ((X 0 - c 0) / R)).comp (X 0)
    (((hasDerivAt_id (X 0)).sub_const (c 0)).div_const R)
  have hL := (hasDerivAt_const (X 0) (G 0 * (X 1 - c 1))).sub
    (((hasDerivAt_id (X 0)).sub_const (c 0)).const_mul (G 1))
  have h := ((hW.mul_const (window ((X 1 - c 1) / R))).mul hL).deriv
  change deriv (fun s => potential R c G (update X 0 s)) (X 0) = _
  simpa [Pi.mul_def, Pi.sub_def, Pi.neg_def, Pi.add_def, potential, comp_def, sub_eq_add_neg, mul_div_assoc, div_eq_mul_inv,
    mul_assoc, mul_comm, mul_left_comm] using h

theorem potential_partial_one (R : ℝ) (c G X : Coord 2) :
    partialD 1 (potential R c G) X =
      (window ((X 0 - c 0) / R) * (windowD ((X 1 - c 1) / R) / R)) *
        (G 0 * (X 1 - c 1) - G 1 * (X 0 - c 0)) +
      (window ((X 0 - c 0) / R) * window ((X 1 - c 1) / R)) * G 0 := by
  have hW := (hasDerivAt_window ((X 1 - c 1) / R)).comp (X 1)
    (((hasDerivAt_id (X 1)).sub_const (c 1)).div_const R)
  have hL := (((hasDerivAt_id (X 1)).sub_const (c 1)).const_mul (G 0)).sub
    (hasDerivAt_const (X 1) (G 1 * (X 0 - c 0)))
  have h := ((hW.const_mul (window ((X 0 - c 0) / R))).mul hL).deriv
  change deriv (fun s => potential R c G (update X 1 s)) (X 1) = _
  simpa [Pi.mul_def, Pi.sub_def, Pi.neg_def, Pi.add_def, potential, comp_def, sub_eq_add_neg, mul_div_assoc, div_eq_mul_inv,
    mul_assoc, mul_comm, mul_left_comm] using h

theorem field_zero_outside {R : ℝ} (hR : 0 < R) (c G X : Coord 2)
    (hX : ∃ i, 3 * R ≤ |X i - c i|) : field R c G X = 0 := by
  obtain ⟨i, hi⟩ := hX
  have hb : 3 ≤ |(X i - c i) / R| := by
    rw [abs_div, abs_of_pos hR, le_div_iff₀ hR]
    exact hi
  fin_cases i
  · change 3 ≤ |(X 0 - c 0) / R| at hb
    ext j
    fin_cases j <;>
      simp [field, rotatedGradient, potential_partial_one, potential_partial_zero,
        window_zero_outside hb, windowD_zero_outside hb]
  · change 3 ≤ |(X 1 - c 1) / R| at hb
    ext j
    fin_cases j <;>
      simp [field, rotatedGradient, potential_partial_one, potential_partial_zero,
        window_zero_outside hb, windowD_zero_outside hb]

theorem field_zero_velocity (R : ℝ) (c X : Coord 2) : field R c 0 X = 0 := by
  ext i
  fin_cases i <;> simp [field, rotatedGradient, potential_partial_one, potential_partial_zero]

theorem field_apply_zero (R : ℝ) (c G X : Coord 2) :
    field R c G X 0 =
      (window ((X 0 - c 0) / R) * (windowD ((X 1 - c 1) / R) / R)) *
        (G 0 * (X 1 - c 1) - G 1 * (X 0 - c 0)) +
      (window ((X 0 - c 0) / R) * window ((X 1 - c 1) / R)) * G 0 := by
  simp [field, rotatedGradient, potential_partial_one]

theorem field_apply_one (R : ℝ) (c G X : Coord 2) :
    field R c G X 1 =
      (window ((X 0 - c 0) / R) * window ((X 1 - c 1) / R)) * G 1 -
      (windowD ((X 0 - c 0) / R) / R * window ((X 1 - c 1) / R)) *
        (G 0 * (X 1 - c 1) - G 1 * (X 0 - c 0)) := by
  simp [field, rotatedGradient, potential_partial_zero]

@[fun_prop] theorem contDiff_field (R : ℝ) (c G : Coord 2) :
    ContDiff ℝ ∞ (field R c G) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ (fun X => field R c G X 0)
    simp only [field_apply_zero]
    fun_prop
  · change ContDiff ℝ ∞ (fun X => field R c G X 1)
    simp only [field_apply_one]
    fun_prop

theorem contDiff_movingField (R : ℝ) {c G : ℝ → Coord 2}
    (hc : ContDiff ℝ ∞ c) (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (fun q : ℝ × Coord 2 => field R (c q.1) (G q.1) q.2) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ (fun q : ℝ × Coord 2 => field R (c q.1) (G q.1) q.2 0)
    simp only [field_apply_zero]
    fun_prop
  · change ContDiff ℝ ∞ (fun q : ℝ × Coord 2 => field R (c q.1) (G q.1) q.2 1)
    simp only [field_apply_one]
    fun_prop

end VelocityDetection.TranslationGates
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_CenterPaths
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

@[fun_prop] theorem contDiff_ramp : ContDiff ℝ ∞ ramp := by
  unfold ramp
  fun_prop

theorem ramp_nonneg (r : ℝ) : 0 ≤ ramp r := Real.smoothTransition.nonneg _

theorem ramp_le_one (r : ℝ) : ramp r ≤ 1 := Real.smoothTransition.le_one _

theorem ramp_zero {r : ℝ} (hr : r ≤ 1 / 4) : ramp r = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem ramp_one {r : ℝ} (hr : 3 / 4 ≤ r) : ramp r = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

@[fun_prop] theorem contDiff_theta (a T : ℝ) (j : ℕ) : ContDiff ℝ ∞ (theta a T j) := by
  unfold theta
  fun_prop

@[fun_prop] theorem contDiff_center (a T S S' σ : ℝ) (k l : ℕ) :
    ContDiff ℝ ∞ (center a T S S' σ k l) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [center] <;> fun_prop

theorem center_source_collar {a T S S' σ t : ℝ} (k l : ℕ)
    (ht : 3 * (t - a) / T ≤ 1 / 4) :
    center a T S S' σ k l t = ![S * k, -S] := by
  have h0 : theta a T 0 t = 0 := ramp_zero (by norm_num only [Nat.cast_ofNat, Nat.cast_zero] <;> linarith)
  have h1 : theta a T 1 t = 0 := ramp_zero (by norm_num only [Nat.cast_ofNat, Nat.cast_zero] <;> linarith)
  have h2 : theta a T 2 t = 0 := ramp_zero (by norm_num only [Nat.cast_ofNat, Nat.cast_zero] <;> linarith)
  simp [center, h0, h1, h2]

theorem center_target_collar {a T S S' σ t : ℝ} (k l : ℕ)
    (ht : 11 / 4 ≤ 3 * (t - a) / T) :
    center a T S S' σ k l t = ![S' * l, σ * S'] := by
  have h0 : theta a T 0 t = 1 := ramp_one (by norm_num only [Nat.cast_ofNat, Nat.cast_zero] <;> linarith)
  have h1 : theta a T 1 t = 1 := ramp_one (by norm_num only [Nat.cast_ofNat, Nat.cast_zero] <;> linarith)
  have h2 : theta a T 2 t = 1 := ramp_one (by norm_num only [Nat.cast_ofNat, Nat.cast_zero] <;> linarith)
  simp [center, h0, h1, h2]

@[fun_prop] theorem contDiff_velocity (a T S S' σ : ℝ) (k l : ℕ) :
    ContDiff ℝ ∞ (deriv (center a T S S' σ k l)) :=
  (contDiff_infty_iff_deriv.mp (contDiff_center a T S S' σ k l)).2

theorem velocity_source_collar {a T S S' σ t : ℝ} (k l : ℕ)
    (ht : 3 * (t - a) / T < 1 / 4) : deriv (center a T S S' σ k l) t = 0 := by
  have hev : ∀ᶠ s in 𝓝 t, 3 * (s - a) / T < 1 / 4 :=
    (isOpen_lt (f := fun s : ℝ => 3 * (s - a) / T) (by fun_prop) continuous_const).mem_nhds ht
  have heq : center a T S S' σ k l =ᶠ[𝓝 t] fun _ => ![S * k, -S] :=
    hev.mono (fun s hs => center_source_collar k l hs.le)
  rw [heq.deriv_eq]
  simp

theorem velocity_target_collar {a T S S' σ t : ℝ} (k l : ℕ)
    (ht : 11 / 4 < 3 * (t - a) / T) : deriv (center a T S S' σ k l) t = 0 := by
  have hev : ∀ᶠ s in 𝓝 t, 11 / 4 < 3 * (s - a) / T :=
    (isOpen_lt continuous_const (g := fun s : ℝ => 3 * (s - a) / T) (by fun_prop)).mem_nhds ht
  have heq : center a T S S' σ k l =ᶠ[𝓝 t] fun _ => ![S' * l, σ * S'] :=
    hev.mono (fun s hs => center_target_collar k l hs.le)
  rw [heq.deriv_eq]
  simp

def gate (R a T S S' σ : ℝ) (k l : ℕ) (t : ℝ) (X : Coord 2) : Coord 2 :=
  TranslationGates.field R (center a T S S' σ k l t)
    (deriv (center a T S S' σ k l) t) X

@[fun_prop] theorem contDiff_gate (R a T S S' σ : ℝ) (k l : ℕ) :
    ContDiff ℝ ∞ (uncurry (gate R a T S S' σ k l)) :=
  TranslationGates.contDiff_movingField R (contDiff_center a T S S' σ k l)
    (contDiff_velocity a T S S' σ k l)

theorem gate_zero_before {T : ℝ} (hT : 0 < T) (R a S S' σ : ℝ) (k l : ℕ)
    {t : ℝ} (ht : t ≤ a) (X : Coord 2) : gate R a T S S' σ k l t X = 0 := by
  unfold gate
  rw [velocity_source_collar k l, TranslationGates.field_zero_velocity]
  have hq : 3 * (t - a) / T ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hT.le
  linarith

theorem gate_zero_after {T : ℝ} (hT : 0 < T) (R a S S' σ : ℝ) (k l : ℕ)
    {t : ℝ} (ht : a + T ≤ t) (X : Coord 2) : gate R a T S S' σ k l t X = 0 := by
  unfold gate
  rw [velocity_target_collar k l, TranslationGates.field_zero_velocity]
  have hq : 3 ≤ 3 * (t - a) / T := (le_div_iff₀ hT).mpr (by linarith)
  linarith

theorem compactSupport_gate {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    (a S S' σ : ℝ) (k l : ℕ) :
    HasCompactSupport (uncurry (gate R a T S S' σ k l)) := by
  let c := center a T S S' σ k l
  let F : ℝ × Coord 2 → ℝ × Coord 2 := fun q => (q.1, c q.1 + q.2)
  have hc : Continuous c := (contDiff_center a T S S' σ k l).continuous
  have hF : Continuous F := continuous_fst.prodMk ((hc.comp continuous_fst).add continuous_snd)
  apply HasCompactSupport.of_support_subset_isCompact
    ((isCompact_Icc.prod (isCompact_Icc : IsCompact (Icc (fun _ : Fin 2 => -3 * R)
      (fun _ : Fin 2 => 3 * R)))).image hF)
  intro q hq
  have ht : q.1 ∈ Icc a (a + T) := by
    constructor
    · exact (lt_of_not_ge (fun h => hq (gate_zero_before hT R a S S' σ k l h q.2))).le
    · exact (lt_of_not_ge (fun h => hq (gate_zero_after hT R a S S' σ k l h q.2))).le
  have hi (i : Fin 2) : |q.2 i - c q.1 i| < 3 * R := by
    apply lt_of_not_ge
    intro h
    exact hq (TranslationGates.field_zero_outside hR _ _ _ ⟨i, h⟩)
  refine ⟨(q.1, q.2 - c q.1), ⟨ht, ?_⟩, ?_⟩
  · exact ⟨fun i => by dsimp <;> linarith [(abs_lt.mp (hi i)).1],
      fun i => by dsimp <;> linarith [(abs_lt.mp (hi i)).2]⟩
  · dsimp [F]
    congr 1
    abel

end VelocityDetection.CenterPaths
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_Expanding
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.Expanding
open scoped BigOperators Topology ContDiff
open Set Function Filter

def count (K D : ℝ) (n : ℕ) : ℝ := K * D ^ n

def spacing (ν K D : ℝ) (n : ℕ) : ℝ := 16 * radius ν K D n

def duration (ν K D : ℝ) (n : ℕ) : ℝ :=
  spacing ν K D (n + 1) * (count K D (n + 1) + 2)

def startTime (ν K D : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => startTime ν K D n + duration ν K D n

theorem lambda_ge_four {D : ℝ} (hD : 1 ≤ D) : 4 ≤ lambda D := by
  dsimp [lambda]
  linarith

theorem initialRadius_lower {ν K D : ℝ} (hν : 0 < ν) (hK : 0 ≤ K) (hD : 1 ≤ D) :
    1024 * 3000 * (1 + ν) ≤ initialRadius ν K D := by
  have hl := lambda_ge_four hD
  have hkd : 0 ≤ K * D := mul_nonneg hK (by linarith)
  have hA : 0 < 1024 * 3000 * (1 + ν) := by positivity
  have hfac : 1 ≤ lambda D * (K * D + 2) := by nlinarith
  have h := mul_le_mul_of_nonneg_left hfac hA.le
  simpa [initialRadius, mul_assoc] using h

theorem radius_ge_one {ν K D : ℝ} (hν : 0 < ν) (hK : 0 ≤ K) (hD : 1 ≤ D) (n : ℕ) :
    1 ≤ radius ν K D n := by
  have hr : 1 ≤ initialRadius ν K D := by
    have := initialRadius_lower hν hK hD
    linarith
  have hl : 1 ≤ lambda D := by linarith [lambda_ge_four hD]
  exact one_le_mul_of_one_le_of_one_le hr (one_le_pow₀ hl)

theorem duration_ge_one {ν K D : ℝ} (hν : 0 < ν) (hK : 0 ≤ K) (hD : 1 ≤ D) (n : ℕ) :
    1 ≤ duration ν K D n := by
  have hc : 0 ≤ count K D (n + 1) := mul_nonneg hK (pow_nonneg (by linarith) _)
  have hr := radius_ge_one hν hK hD (n + 1)
  show 1 ≤ 16 * radius ν K D (n + 1) * (count K D (n + 1) + 2)
  nlinarith

theorem startTime_ge {ν K D : ℝ} (hν : 0 < ν) (hK : 0 ≤ K) (hD : 1 ≤ D) (n : ℕ) :
    (n : ℝ) + 1 ≤ startTime ν K D n := by
  induction n with
  | zero => simp [startTime]
  | succ n ih =>
    rw [startTime, Nat.cast_add, Nat.cast_one]
    linarith [duration_ge_one hν hK hD n]

end VelocityDetection.Expanding
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_StageCounts
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.Expanding
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators

theorem count_mono {K D : ℝ} (hK : 0 ≤ K) (hD : 1 ≤ D) : Monotone (count K D) := by
  intro n m hnm
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD hnm) hK

end VelocityDetection.Expanding
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_UniformDerivatives
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.UniformDerivatives
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
variable {I E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem compact {f : E → F} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    Bounded (fun _ : I => f) := by
  intro n
  have h := ((hf.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm).bddAbove_range_of_hasCompactSupport
    (hfc.iteratedFDeriv n).norm
  obtain ⟨C, hC⟩ := h
  refine ⟨max 0 C, le_max_left _ _, fun _ x => ?_⟩
  exact (hC (mem_range_self x)).trans (le_max_right _ _)

end VelocityDetection.UniformDerivatives
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_JointCalculus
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

def dAlong (v : E) (f : E → F) (q : E) : F := fderiv ℝ f q v

@[fun_prop] theorem contDiff_dAlong (v : E) {f : E → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (dAlong v f) :=
  (contDiff_infty_iff_fderiv.mp hf).2.clm_apply contDiff_const

theorem eventuallyEq_dAlong (v : E) {f g : E → F} {q : E} (h : f =ᶠ[𝓝 q] g) :
    dAlong v f =ᶠ[𝓝 q] dAlong v g := (h.fderiv (𝕜 := ℝ)).mono (fun _ h => congrArg (fun A => A v) h)

theorem spatialD_eq {n : ℕ} {f : ScalarField n}
    (hf : ContDiff ℝ ∞ (uncurry f)) (i : Fin n) (t : ℝ) (X : Coord n) :
    spatialD i f t X = dAlong (0, Pi.single i 1) (uncurry f) (t, X) := by
  have hline : HasDerivAt (fun s => f t (update X i s))
      (dAlong (0, Pi.single i 1) (uncurry f) (t, X)) (X i) := by
    have hd := (hf.differentiable (by simp) (t, update X i (X i))).hasFDerivAt
    have harg := (hasDerivAt_const (X i) t).prodMk (hasDerivAt_update X i (X i))
    simpa only [comp_def, update_eq_self, dAlong, uncurry_apply_pair] using
      hd.comp_hasDerivAt (X i) harg
  exact hline.deriv

def residual (ν : ℝ) (a : ℝ × Coord 2 → Coord 2) (q : ℝ × Coord 2) (i : Fin 2) : ℝ :=
  dAlong (1, 0) (fun p => a p i) q +
    a q 0 * dAlong (0, Pi.single 0 1) (fun p => a p i) q +
    a q 1 * dAlong (0, Pi.single 1 1) (fun p => a p i) q -
    ν * (dAlong (0, Pi.single 0 1) (dAlong (0, Pi.single 0 1) (fun p => a p i)) q +
      dAlong (0, Pi.single 1 1) (dAlong (0, Pi.single 1 1) (fun p => a p i)) q)

@[fun_prop] theorem contDiff_residual (ν : ℝ) {a : ℝ × Coord 2 → Coord 2}
    (ha : ContDiff ℝ ∞ a) : ContDiff ℝ ∞ (residual ν a) := by
  apply contDiff_pi.mpr
  intro i
  have h (j : Fin 2) : ContDiff ℝ ∞ (fun p => a p j) := (contDiff_apply ℝ ℝ j).comp ha
  unfold residual
  exact (((contDiff_dAlong _ (h i)).add ((h 0).mul (contDiff_dAlong _ (h i)))).add
    ((h 1).mul (contDiff_dAlong _ (h i)))).sub
    (contDiff_const.mul ((contDiff_dAlong _ (contDiff_dAlong _ (h i))).add
      (contDiff_dAlong _ (contDiff_dAlong _ (h i)))))

end VelocityDetection.JointCalculus
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_JointCalculusHorizontalLinear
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

def horizontalLinear : Coord 3 →L[ℝ] Coord 2 :=
  ContinuousLinearMap.pi ![ContinuousLinearMap.proj 0, ContinuousLinearMap.proj 1]

@[simp] theorem horizontalLinear_apply (X : Coord 3) : horizontalLinear X = horizontal X := by
  ext i
  fin_cases i <;> simp [horizontalLinear, horizontal]

def projection : (ℝ × Coord 3) →L[ℝ] (ℝ × Coord 2) :=
  (ContinuousLinearMap.fst ℝ ℝ (Coord 3)).prod
    (horizontalLinear.comp (ContinuousLinearMap.snd ℝ ℝ (Coord 3)))

@[simp] theorem projection_apply (q : ℝ × Coord 3) :
    projection q = (q.1, horizontal q.2) := by simp [projection]

def lift (a : ℝ × Coord 2 → Coord 2) (g : ℝ × Coord 2 → ℝ) (q : ℝ × Coord 3) : Coord 3 :=
  ![a (projection q) 0, a (projection q) 1, g (projection q)]

@[fun_prop] theorem contDiff_lift {a : ℝ × Coord 2 → Coord 2} {g : ℝ × Coord 2 → ℝ}
    (ha : ContDiff ℝ ∞ a) (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (lift a g) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ (fun q => a (projection q) 0)
    exact (contDiff_apply ℝ ℝ 0).comp (ha.comp projection.contDiff)
  · change ContDiff ℝ ∞ (fun q => a (projection q) 1)
    exact (contDiff_apply ℝ ℝ 1).comp (ha.comp projection.contDiff)
  · exact hg.comp projection.contDiff

end VelocityDetection.JointCalculus
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_RoutingData
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
open scoped Topology ContDiff BigOperators ZeroAtInfty

structure RoutingData where
  K : ℝ
  D : ℝ
  K_nonneg : 0 ≤ K
  D_ge_one : 1 ≤ D
  Instruction : ℕ → Type
  finite : ∀ n, Fintype (Instruction n)
  source : ∀ n, Instruction n → ℕ
  target : ∀ n, Instruction n → ℕ
  sign : ∀ n, Instruction n → ℝ
  source_injective : ∀ n, Injective (source n)
  target_injective : ∀ n, Injective (target n)
  source_count : ∀ n c, (source n c : ℝ) ≤ Expanding.count K D n
  target_count : ∀ n c, (target n c : ℝ) ≤ Expanding.count K D (n + 1)
  abs_sign : ∀ n c, |sign n c| = 1

instance instFintypeInstruction (A : RoutingData) (n : ℕ) : Fintype (A.Instruction n) := A.finite n

end VelocityDetection
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_RoutingArray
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
open Expanding UniformDerivatives JointCalculus SmoothProfiles
variable (A : RoutingData) (ν : ℝ)

def path (n : ℕ) (c : A.Instruction n) : ℝ → Coord 2 :=
  CenterPaths.center (startTime ν A.K A.D n)
    (duration ν A.K A.D n)
    (spacing ν A.K A.D n) (spacing ν A.K A.D (n + 1))
    (A.sign n c) (A.source n c) (A.target n c)

def stage (n : ℕ) : VectorField 2 := fun t X =>
  ∑ c : A.Instruction n, TranslationGates.field
    (radius ν A.K A.D n) (path A ν n c t)
    (deriv (path A ν n c) t) X

@[fun_prop] theorem contDiff_path (n : ℕ) (c : A.Instruction n) :
    ContDiff ℝ ∞ (path A ν n c) := by unfold path; fun_prop

@[fun_prop] theorem contDiff_stage (n : ℕ) :
    ContDiff ℝ ∞ (fun q : ℝ × Coord 2 => stage A ν n q.1 q.2) := by
  dsimp [stage]
  apply ContDiff.sum
  intro c _
  exact TranslationGates.contDiff_movingField _ (contDiff_path A ν n c)
    ((contDiff_infty_iff_deriv.mp (contDiff_path A ν n c)).2)

theorem stage_zero_before (hν : 0 < ν) (n : ℕ) {t : ℝ}
    (ht : t ≤ startTime ν A.K A.D n) (X : Coord 2) :
    stage A ν n t X = 0 := by
  apply Finset.sum_eq_zero
  intro c _
  change CenterPaths.gate _ _ _ _ _ _ _ _ t X = 0
  exact CenterPaths.gate_zero_before
    (lt_of_lt_of_le (by norm_num) (duration_ge_one hν A.K_nonneg A.D_ge_one n))
    _ _ _ _ _ _ _ ht X

theorem compactSupport_stage (hν : 0 < ν) (n : ℕ) :
    HasCompactSupport (fun q : ℝ × Coord 2 => stage A ν n q.1 q.2) := by
  have h (c : A.Instruction n) : HasCompactSupport
      (fun q : ℝ × Coord 2 => TranslationGates.field
        (radius ν A.K A.D n) (path A ν n c q.1)
        (deriv (path A ν n c) q.1) q.2) := by
    apply CenterPaths.compactSupport_gate
    · linarith [radius_ge_one hν A.K_nonneg A.D_ge_one n]
    · linarith [duration_ge_one hν A.K_nonneg A.D_ge_one n]
  simpa only [stage, Finset.sum_fn] using HasCompactSupport.finset_sum
    (s := Finset.univ) (fun c _ => h c)

def field : VectorField 2 := fun t X => ∑' n : ℕ, stage A ν n t X

theorem field_eq_finite (hν : 0 < ν) {Q : ℕ} {t : ℝ} (ht : t < Q) (X : Coord 2) :
    field A ν t X = ∑ n ∈ Finset.range Q, stage A ν n t X := by
  apply tsum_eq_sum
  intro n hn
  apply stage_zero_before A ν hν n _ X
  have hn' : Q ≤ n := by simpa using hn
  have hc : (Q : ℝ) ≤ n := by exact_mod_cast hn'
  linarith [startTime_ge hν A.K_nonneg A.D_ge_one n]

@[fun_prop] theorem contDiff_field (hν : 0 < ν) :
    ContDiff ℝ ∞ (fun q : ℝ × Coord 2 => field A ν q.1 q.2) := by
  apply contDiff_iff_contDiffAt.mpr
  intro q
  obtain ⟨Q, hQ⟩ := exists_nat_gt q.1
  have hs : ContDiff ℝ ∞ (fun p : ℝ × Coord 2 =>
      ∑ n ∈ Finset.range Q, stage A ν n p.1 p.2) :=
    ContDiff.sum (fun n _ => contDiff_stage A ν n)
  apply hs.contDiffAt.congr_of_eventuallyEq
  have hev : ∀ᶠ p : ℝ × Coord 2 in 𝓝 q, p.1 < Q :=
    (isOpen_lt continuous_fst continuous_const).mem_nhds hQ
  exact hev.mono (fun p hp => field_eq_finite A ν hν hp p.2)

theorem field_at_rest (hν : 0 < ν) {t : ℝ} (ht : t ≤ 1) (X : Coord 2) :
    field A ν t X = 0 := by
  change (∑' n : ℕ, stage A ν n t X) = 0
  calc
    _ = ∑' n : ℕ, (0 : Coord 2) := by
      apply tsum_congr
      intro n
      apply stage_zero_before A ν hν n _ X
      linarith [startTime_ge hν A.K_nonneg A.D_ge_one n, Nat.cast_nonneg (α := ℝ) n]
    _ = _ := tsum_zero

theorem finiteCylinderSupport (hν : 0 < ν) (T : ℝ) :
    ∃ K : Set (Coord 2), IsCompact K ∧ ∀ t, 0 ≤ t → t ≤ T →
      ∀ X, X ∉ K → field A ν t X = 0 := by
  obtain ⟨Q, hQ⟩ := exists_nat_gt T
  let f : ℝ × Coord 2 → Coord 2 :=
    fun q => ∑ n ∈ Finset.range Q, stage A ν n q.1 q.2
  have hf : HasCompactSupport f := by
    simpa only [Finset.sum_fn, f] using HasCompactSupport.finset_sum
      (fun n (_ : n ∈ Finset.range Q) => compactSupport_stage A ν hν n)
  refine ⟨Prod.snd '' tsupport f, hf.image continuous_snd, ?_⟩
  intro t _ ht X hX
  rw [field_eq_finite A ν hν (ht.trans_lt hQ)]
  change f (t, X) = 0
  apply image_eq_zero_of_notMem_tsupport
  intro hp
  exact hX ⟨(t, X), hp, rfl⟩

def gate (n : ℕ) (c : A.Instruction n) (q : ℝ × Coord 2) : Coord 2 :=
  TranslationGates.field (radius ν A.K A.D n)
    (path A ν n c q.1) (deriv (path A ν n c) q.1) q.2

@[fun_prop] theorem contDiff_gate (n : ℕ) (c : A.Instruction n) :
    ContDiff ℝ ∞ (gate A ν n c) :=
  TranslationGates.contDiff_movingField _ (contDiff_path A ν n c)
    ((contDiff_infty_iff_deriv.mp (contDiff_path A ν n c)).2)

def force (p : Coord 2) : VectorField 3 := fun t X =>
  lift (residual ν (uncurry (field A ν))) (uncurry (impulse p)) (t, X)

@[fun_prop] theorem contDiff_force (hν : 0 < ν) (p : Coord 2) :
    ContDiff ℝ ∞ (uncurry (force A ν p)) :=
  contDiff_lift (contDiff_residual ν (contDiff_field A ν hν))
    (contDiff_impulse p)

end VelocityDetection.RoutingArray
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_Cylinder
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

abbrev lap (f : Space → ℝ) (x : Space) : ℝ := ∑ i, D i (D i f) x

end VelocityDetection.Cylinder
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

def split (y : Coord 3) : Space := (horizontal y, y 2)

end VelocityDetection.Cylinder
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_CylinderUniqueness
attribute [-simp] _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply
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

@[simp] theorem split_join (x : Space) : split (join x) = x := by
  ext i
  · fin_cases i <;> simp [split, join, horizontal]
  · simp [split, join]

@[simp] theorem join_split (y : Coord 3) : join (split y) = y := by
  ext i
  fin_cases i <;> simp [join, split, horizontal]

end VelocityDetection.Cylinder
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_TailDifferentiability
attribute [-simp] _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply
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

@[simp] theorem eval_apply (X : Coord 2) (f : compatible 2) : eval X f = f.val.1 X := rfl

end VelocityDetection.TailSpace
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_HeatKernels
attribute [-simp] _root_.OAI.VelocityDetection.Cylinder.join_split _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.TailSpace.eval_apply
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
open ProbabilityTheory

def normal (n : ℕ) (X : Coord n) : ℝ := ∏ i : Fin n, gaussianPDFReal 0 1 (X i)

theorem normal_nonneg (n : ℕ) (X : Coord n) : 0 ≤ normal n X :=
  Finset.prod_nonneg (fun _ _ => gaussianPDFReal_nonneg _ _ _)

theorem integrable_normal (n : ℕ) : Integrable (normal n) :=
  Integrable.fintype_prod (fun _ : Fin n => integrable_gaussianPDFReal 0 1)

@[simp] theorem integral_normal (n : ℕ) : ∫ X, normal n X = 1 := by
  simp only [normal]
  rw [integral_fintype_prod_volume_eq_prod]
  simp [integral_gaussianPDFReal_eq_one 0 one_ne_zero]

theorem normal_two (X : Coord 2) :
    normal 2 X = (2 * Real.pi)⁻¹ * Real.exp (-(X 0 ^ 2 + X 1 ^ 2) / 2) := by
  simp only [normal, Fin.prod_univ_two, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  calc
    (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(X 0) ^ 2 / 2) *
        ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(X 1) ^ 2 / 2)) =
        ((Real.sqrt (2 * Real.pi)) ^ 2)⁻¹ *
          Real.exp (-(X 0) ^ 2 / 2 + -(X 1) ^ 2 / 2) := by
      rw [← inv_pow, Real.exp_add]
      ring
    _ = _ := by
      rw [Real.sq_sqrt (by positivity)]
      congr 2
      ring

def rescale {n : ℕ} (k : Coord n → ℝ) (r : ℝ) (X : Coord n) : ℝ :=
  (r ^ n)⁻¹ * k (r⁻¹ • X)

theorem integrable_rescale {n : ℕ} {k : Coord n → ℝ} (hk : Integrable k)
    {r : ℝ} (hr : 0 < r) : Integrable (rescale k r) :=
  (hk.comp_smul (inv_ne_zero hr.ne')).const_mul _

theorem integral_rescale {n : ℕ} (k : Coord n → ℝ) {r : ℝ} (hr : 0 < r) :
    ∫ X, rescale k r X = ∫ X, k X := by
  simp only [rescale]
  rw [integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg volume k hr.le]
  simp only [Coord, Module.finrank_pi, Fintype.card_fin, smul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hr.ne'), one_mul]

def kernel (ν t : ℝ) (X : Coord 2) : ℝ :=
  (4 * Real.pi * ν * t)⁻¹ * Real.exp (-(X 0 ^ 2 + X 1 ^ 2) / (4 * ν * t))

theorem kernel_eq_rescale {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) :
    kernel ν t = rescale (normal 2) (Real.sqrt (2 * ν * t)) := by
  funext X
  have hs : Real.sqrt (2 * ν * t) ^ 2 = 2 * ν * t := Real.sq_sqrt (by positivity)
  simp only [kernel, rescale, normal_two, Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow, hs]
  rw [← mul_assoc]
  congr 1
  · field_simp [Real.pi_ne_zero, hν.ne', ht.ne']
    ring
  · congr 1
    field_simp [hν.ne', ht.ne']
    ring

@[simp] theorem integral_kernel {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) :
    ∫ X, kernel ν t X = 1 := by
  rw [kernel_eq_rescale hν ht, integral_rescale _ (Real.sqrt_pos.mpr (by positivity)),
    integral_normal]

end VelocityDetection.HeatKernels
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_HeatKernelsContDiffKernel
attribute [-simp] _root_.OAI.VelocityDetection.Cylinder.join_split _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.TailSpace.eval_apply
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

theorem partialD_kernel (ν t : ℝ) (i : Fin 2) (X : Coord 2) :
    partialD i (kernel ν t) X = -(X i / (2 * ν * t)) * kernel ν t X := by
  let q : Coord 2 → ℝ := fun Y => -(Y 0 ^ 2 + Y 1 ^ 2) * (4 * ν * t)⁻¹
  have hq (Y : Coord 2) : HasFDerivAt q
      ((4 * ν * t)⁻¹ • -((2 * Y 0) • (ContinuousLinearMap.proj 0 : Coord 2 →L[ℝ] ℝ) +
        (2 * Y 1) • (ContinuousLinearMap.proj 1 : Coord 2 →L[ℝ] ℝ))) Y := by
    convert (((hasFDerivAt_apply (𝕜 := ℝ) 0 Y).pow 2).add
      ((hasFDerivAt_apply (𝕜 := ℝ) 1 Y).pow 2)).neg.const_mul (4 * ν * t)⁻¹ using 1 <;> first | (with_reducible_and_instances rfl) | (try rfl)
    · funext Z; dsimp [q] <;> ring
    · simp
  have hk (Y : Coord 2) : HasFDerivAt (kernel ν t)
      ((4 * Real.pi * ν * t)⁻¹ • (Real.exp (q Y) •
      ((4 * ν * t)⁻¹ • -((2 * Y 0) • (ContinuousLinearMap.proj 0 : Coord 2 →L[ℝ] ℝ) +
        (2 * Y 1) • (ContinuousLinearMap.proj 1 : Coord 2 →L[ℝ] ℝ))))) Y := by
    change HasFDerivAt (fun Z => (4 * Real.pi * ν * t)⁻¹ *
      Real.exp (-(Z 0 ^ 2 + Z 1 ^ 2) / (4 * ν * t))) _ Y
    simpa only [q, div_eq_mul_inv] using (hq Y).exp.const_mul (4 * Real.pi * ν * t)⁻¹
  rw [partialD_eq_fderiv i (fun Y => (hk Y).differentiableAt), (hk X).fderiv]
  simp only [smul_apply, neg_apply, add_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  fin_cases i <;> simp [kernel, q, div_eq_mul_inv, mul_inv_rev] <;> ring

def momentKernel (i : Fin 2) (Y : Coord 2) : ℝ := Y i * normal 2 Y

theorem integrable_weighted_gaussian : Integrable (fun y : ℝ => y * gaussianPDFReal 0 1 y) := by
  have hh := (integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
    (Real.sqrt (2 * Real.pi))⁻¹
  convert hh using 1
  all_goals try with_reducible_and_instances rfl
  funext y
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  have he : -y ^ 2 / 2 = -(1 / 2 : ℝ) * y ^ 2 := by ring
  rw [he]
  ring

theorem integrable_momentKernel (i : Fin 2) : Integrable (momentKernel i) := by
  let w : Fin 2 → ℝ → ℝ := fun j y => if j = i then y * gaussianPDFReal 0 1 y else gaussianPDFReal 0 1 y
  have hw (j : Fin 2) : Integrable (w j) := by
    by_cases hj : j = i
    · simpa [w, hj] using integrable_weighted_gaussian
    · simpa [w, hj] using integrable_gaussianPDFReal 0 1
  have hh : Integrable (fun Y : Coord 2 => ∏ j : Fin 2, w j (Y j)) := Integrable.fintype_prod hw
  convert hh using 1
  all_goals try with_reducible_and_instances rfl
  funext Y
  fin_cases i <;> simp [momentKernel, normal, Fin.prod_univ_two, w] <;> ring

theorem partialD_kernel_rescale {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) (i : Fin 2) :
    partialD i (kernel ν t) = fun X =>
      -(Real.sqrt (2 * ν * t))⁻¹ *
        rescale (momentKernel i) (Real.sqrt (2 * ν * t)) X := by
  have hr : 0 < Real.sqrt (2 * ν * t) := Real.sqrt_pos.mpr (by positivity)
  have hs : Real.sqrt (2 * ν * t) ^ 2 = 2 * ν * t := Real.sq_sqrt (by positivity)
  funext X
  rw [partialD_kernel, kernel_eq_rescale hν ht]
  simp only [rescale, momentKernel, Pi.smul_apply, smul_eq_mul]
  have hi : (2 * ν * t)⁻¹ = (Real.sqrt (2 * ν * t))⁻¹ * (Real.sqrt (2 * ν * t))⁻¹ := by
    calc
      (2 * ν * t)⁻¹ = (Real.sqrt (2 * ν * t) ^ 2)⁻¹ := congrArg Inv.inv hs.symm
      _ = _ := by rw [pow_two, mul_inv_rev]
  rw [div_eq_mul_inv, hi]
  ring

theorem integrable_partialD_kernel {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) (i : Fin 2) :
    Integrable (partialD i (kernel ν t)) := by
  rw [partialD_kernel_rescale hν ht]
  exact (integrable_rescale (integrable_momentKernel i)
    (Real.sqrt_pos.mpr (by positivity))).const_mul _

def absoluteMoment (i : Fin 2) : ℝ := ∫ Y, ‖momentKernel i Y‖

theorem absoluteMoment_nonneg (i : Fin 2) : 0 ≤ absoluteMoment i :=
  integral_nonneg (fun _ => norm_nonneg _)

end VelocityDetection.HeatKernels
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_HeatKernelsNormalTwoNeg
attribute [-simp] _root_.OAI.VelocityDetection.Cylinder.join_split _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.TailSpace.eval_apply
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

@[simp] theorem normal_two_neg (Y : Coord 2) : normal 2 (-Y) = normal 2 Y := by
  simp [normal_two]

end VelocityDetection.HeatKernels
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_PeriodicSpace
attribute [-simp] _root_.OAI.VelocityDetection.Cylinder.join_split _root_.OAI.VelocityDetection.HeatKernels.integral_kernel _root_.OAI.VelocityDetection.HeatKernels.integral_normal _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.TailSpace.eval_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.PeriodicSpace
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators BoundedContinuousFunction

abbrev compatible (n : ℕ) := C(Torus n, ℝ)

theorem continuous_cover (n : ℕ) : Continuous (@cover n) := by
  apply continuous_pi
  intro i
  exact QuotientAddGroup.continuous_mk.comp (continuous_apply i)

theorem cover_surjective (n : ℕ) : Surjective (@cover n) := by
  intro Z
  choose X hX using fun i => QuotientAddGroup.mk_surjective (Z i)
  exact ⟨X, funext hX⟩

@[simp] theorem cover_add {n : ℕ} (X Y : Coord n) : cover (X + Y) = cover X + cover Y := rfl

@[simp] theorem cover_zero {n : ℕ} : cover (0 : Coord n) = 0 := rfl

def realLift {n : ℕ} (f : compatible n) : Coord n →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun X => f (cover X))
    (f.continuous.comp (continuous_cover n)) ‖f‖
    (fun X => ContinuousMap.norm_coe_le_norm f (cover X))

@[simp] theorem realLift_apply {n : ℕ} (f : compatible n) (X : Coord n) :
    realLift f X = f (cover X) := rfl

@[simp] theorem realLift_zero {n : ℕ} : realLift (0 : compatible n) = 0 := by ext; rfl

@[simp] theorem realLift_add {n : ℕ} (f g : compatible n) :
    realLift (f + g) = realLift f + realLift g := by ext; rfl

@[simp] theorem realLift_neg {n : ℕ} (f : compatible n) : realLift (-f) = -realLift f := by ext; rfl

@[simp] theorem realLift_sub {n : ℕ} (f g : compatible n) :
    realLift (f - g) = realLift f - realLift g := by ext; rfl

@[simp] theorem realLift_smul {n : ℕ} (c : ℝ) (f : compatible n) :
    realLift (c • f) = c • realLift f := by ext; rfl

theorem ext_fun {n : ℕ} {f g : compatible n}
    (h : ∀ X, realLift f X = realLift g X) : f = g := by
  ext Z
  obtain ⟨X, rfl⟩ := cover_surjective n Z
  exact h X

@[simp] theorem norm_realLift {n : ℕ} (f : compatible n) : ‖realLift f‖ = ‖f‖ := by
  apply le_antisymm
  · apply (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr
    intro X
    exact ContinuousMap.norm_coe_le_norm f (cover X)
  · apply (ContinuousMap.norm_le _ (norm_nonneg (realLift f))).mpr
    intro Z
    obtain ⟨X, rfl⟩ := cover_surjective n Z
    exact BoundedContinuousFunction.norm_coe_le_norm (realLift f) X

def realLiftLI {n : ℕ} : compatible n →ₗᵢ[ℝ] (Coord n →ᵇ ℝ) where
  toFun := realLift
  map_add' := realLift_add
  map_smul' := realLift_smul
  norm_map' := norm_realLift

def translate {n : ℕ} (Y : Coord n) (v : compatible n) : compatible n :=
  v.comp ⟨fun Z => Z + cover Y, continuous_id.add_const _⟩

@[simp] theorem translate_apply {n : ℕ} (Y : Coord n) (v : compatible n) (X : Coord n) :
    realLift (translate Y v) X = realLift v (X + Y) := rfl

@[simp] theorem translate_zero {n : ℕ} (v : compatible n) : translate 0 v = v := by
  apply ext_fun
  intro X
  simp only [translate_apply, add_zero]

@[simp] theorem translate_add {n : ℕ} (Y Z : Coord n) (v : compatible n) :
    translate (Y + Z) v = translate Y (translate Z v) := by
  apply ext_fun
  intro X
  simp only [translate_apply, add_assoc]

theorem norm_translate_le {n : ℕ} (Y : Coord n) (v : compatible n) :
    ‖translate Y v‖ ≤ ‖v‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg v)).mpr
  intro Z
  exact ContinuousMap.norm_coe_le_norm v (Z + cover Y)

@[simp] theorem norm_translate {n : ℕ} (Y : Coord n) (v : compatible n) :
    ‖translate Y v‖ = ‖v‖ := by
  apply le_antisymm (norm_translate_le _ _)
  have he : translate (-Y) (translate Y v) = v := by
    rw [← translate_add, neg_add_cancel, translate_zero]
  simpa only [he] using norm_translate_le (-Y) (translate Y v)

theorem continuous_translate {n : ℕ} (v : compatible n) :
    Continuous (fun Y : Coord n => translate Y v) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact v.continuous.comp (continuous_snd.add ((continuous_cover n).comp continuous_fst))

end VelocityDetection.PeriodicSpace
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_TailCompleteness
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

theorem compatible_closed (n : ℕ) : IsClosed (compatible n : Set
    (C₀(Coord n, ℝ) × Lp ℝ 1 (volume : Measure (Coord n)))) := by
  apply IsSeqClosed.isClosed
  intro F f hF hlim
  have hc : Tendsto (fun j => (F j).1) atTop (𝓝 f.1) := (continuous_fst.tendsto f).comp hlim
  have hl : Tendsto (fun j => (F j).2) atTop (𝓝 f.2) := (continuous_snd.tendsto f).comp hlim
  obtain ⟨k, hk, hkae⟩ := (tendstoInMeasure_of_tendsto_Lp hl).exists_seq_tendsto_ae
  have heq : ∀ᵐ X ∂(volume : Measure (Coord n)), ∀ j, (F j).2 X = (F j).1 X :=
    ae_all_iff.mpr hF
  change (fun X => f.2 X) =ᵐ[volume] (fun X => f.1 X)
  filter_upwards [hkae, heq] with X hx heqX
  have hx' : Tendsto (fun j => (F (k j)).1 X) atTop (𝓝 (f.1 X)) :=
    ((ZeroAtInftyContinuousMap.tendsto_iff_tendstoUniformly.mp hc).tendsto_at X).comp hk.tendsto_atTop
  have hh : Tendsto (fun j => (F (k j)).2 X) atTop (𝓝 (f.1 X)) := by
    simpa only [heqX] using hx'
  exact tendsto_nhds_unique hx hh

instance instCompleteSpaceSubtypeProdZeroAtInftyContinuousMapCoordRealAEEqFunVolumeMemAddSubgroupLpOfNatENNRealSubmoduleCompatible (n : ℕ) : CompleteSpace (compatible n) :=
  (compatible_closed n).isComplete.completeSpace_coe

end VelocityDetection.TailSpace
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_CompactTails
attribute [-simp] _root_.OAI.VelocityDetection.HeatKernels.integral_kernel _root_.OAI.VelocityDetection.HeatKernels.integral_normal _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero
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

def ofCompact {n : ℕ} (f : Coord n → ℝ)
    (hf : Continuous f) (hc : HasCompactSupport f) : compatible n :=
  ⟨(⟨⟨f, hf⟩, hc.is_zero_at_infty⟩,
     (memLp_one_iff_integrable.mpr (hf.integrable_of_hasCompactSupport hc)).toLp f),
    (memLp_one_iff_integrable.mpr (hf.integrable_of_hasCompactSupport hc)).coeFn_toLp⟩

@[simp] theorem ofCompact_apply {n : ℕ} (f : Coord n → ℝ)
    (hf : Continuous f) (hc : HasCompactSupport f) (X : Coord n) :
    (ofCompact f hf hc).val.1 X = f X := rfl

theorem ext_fun {n : ℕ} {v w : compatible n}
    (h : ∀ X, v.val.1 X = w.val.1 X) : v = w := by
  apply Subtype.ext
  apply Prod.ext
  · exact ZeroAtInftyContinuousMap.ext h
  · apply Lp.ext
    filter_upwards [v.property, w.property] with X hv hw
    exact hv.trans ((h X).trans hw.symm)

theorem norm_le_of_support {n : ℕ} (v : compatible n) {K : Set (Coord n)}
    (hK : IsCompact K) {B : ℝ} (hB : 0 ≤ B)
    (hs : ∀ X ∉ K, v.val.1 X = 0)
    (hb : ∀ X, ‖v.val.1 X‖ ≤ B) :
    ‖v‖ ≤ (1 + volume.real K) * B := by
  have h₀ : ‖v.val.1‖ ≤ B := by
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    exact (BoundedContinuousFunction.norm_le hB).mpr hb
  have hi : Integrable (K.indicator (fun _ : Coord n => B)) volume := by
    exact (integrableOn_const (C := B) hK.measure_lt_top.ne).integrable_indicator hK.measurableSet
  have h₁ : ‖v.val.2‖ ≤ volume.real K * B := by
    rw [L1.norm_eq_integral_norm]
    have hv : (fun X => v.val.2 X) =ᵐ[volume] (fun X => v.val.1 X) := v.property
    calc
      (∫ X, ‖v.val.2 X‖) = ∫ X, ‖v.val.1 X‖ := integral_congr_ae (hv.fun_comp norm)
      _ ≤ ∫ X, K.indicator (fun _ : Coord n => B) X := by
        apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) hi
        filter_upwards [] with X
        by_cases hX : X ∈ K
        · simpa only [Set.indicator_of_mem hX] using hb X
        · simp [hX, hs X hX]
      _ = volume.real K * B := by
        rw [integral_indicator hK.measurableSet, setIntegral_const]
        rfl
  change max ‖v.val.1‖ ‖v.val.2‖ ≤ _
  refine max_le ?_ ?_
  · nlinarith [measureReal_nonneg (μ := (volume : Measure (Coord n))) (s := K)]
  · nlinarith [measureReal_nonneg (μ := (volume : Measure (Coord n))) (s := K)]

def LocalHorizontalSupport (f : ScalarField 2) : Prop :=
  ∀ T : ℝ, 0 ≤ T → ∃ K : Set (Coord 2), IsCompact K ∧
    ∀ t, |t| ≤ T → ∀ X ∉ K, f t X = 0

theorem LocalHorizontalSupport.slice {f : ScalarField 2}
    (hf : LocalHorizontalSupport f) (t : ℝ) : HasCompactSupport (f t) := by
  obtain ⟨K, hK, hzero⟩ := hf |t| (abs_nonneg _)
  apply HasCompactSupport.of_support_subset_isCompact hK
  intro X hX
  by_contra hnot
  exact hX (hzero t le_rfl X hnot)

theorem continuous_intersection_of_support (F : ℝ → compatible 2)
    (hf : Continuous (fun q : ℝ × Coord 2 => (F q.1).val.1 q.2))
    (hs : LocalHorizontalSupport (fun t X => (F t).val.1 X)) : Continuous F := by
  rw [continuous_iff_continuousAt]
  intro t
  obtain ⟨K, hK, hzero⟩ := hs (|t| + 1) (by positivity)
  change ∀ r, |r| ≤ |t| + 1 → ∀ X ∉ K, (F r).val.1 X = 0 at hzero
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let G : C(ℝ, C(K, ℝ)) := ContinuousMap.curry ⟨fun q : ℝ × K => (F q.1).val.1 q.2.val,
    hf.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩
  have hG : Continuous G := G.continuous
  have hT : ∀ᶠ s in 𝓝 t, |s| ≤ |t| + 1 := by
    filter_upwards [(continuous_abs.tendsto t).eventually (gt_mem_nhds (by linarith : |t| < |t| + 1))] with s hs
    exact hs.le
  change Tendsto F (𝓝 t) (𝓝 (F t))
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hV : 0 ≤ volume.real K := measureReal_nonneg
  have hC : 0 < 1 + volume.real K := by linarith
  have hε' : 0 < ε / (2 * (1 + volume.real K)) := div_pos hε (by positivity)
  have H := (Metric.tendsto_nhds.mp (hG.tendsto t)) _ hε'
  filter_upwards [H, hT] with s hdist hst
  rw [dist_eq_norm] at hdist
  change dist (F s).val (F t).val < ε
  rw [dist_eq_norm]
  change ‖F s - F t‖ < ε
  have hbound (X : Coord 2) : ‖(F s - F t).val.1 X‖ ≤ ε / (2 * (1 + volume.real K)) := by
    by_cases hX : X ∈ K
    · calc
        ‖(F s - F t).val.1 X‖ = ‖(G s - G t) ⟨X, hX⟩‖ := rfl
        _ ≤ ‖G s - G t‖ := ContinuousMap.norm_coe_le_norm _ _
        _ ≤ _ := hdist.le
    · change ‖(F s).val.1 X - (F t).val.1 X‖ ≤ _
      rw [hzero s hst X hX, hzero t (by linarith [le_abs_self t] : |t| ≤ |t| + 1) X hX]
      simpa using hε'.le
  have hz (X : Coord 2) (hX : X ∉ K) : (F s - F t).val.1 X = 0 := by
    change (F s).val.1 X - (F t).val.1 X = 0
    rw [hzero s hst X hX, hzero t (by linarith : |t| ≤ |t| + 1) X hX, sub_self]
  have hh := norm_le_of_support (F s - F t) hK hε'.le hz hbound
  have heq : (1 + volume.real K) * (ε / (2 * (1 + volume.real K))) = ε / 2 := by
    field_simp [hC.ne']
  exact hh.trans_lt (by rw [heq]; linarith)

theorem continuous_ofCompact_curve {f : ScalarField 2}
    (hf : Continuous (uncurry f)) (hs : LocalHorizontalSupport f) :
    Continuous (fun t => ofCompact (f t)
      (hf.comp (continuous_const.prodMk continuous_id)) (hs.slice t)) := by
  apply continuous_intersection_of_support
  · exact hf
  · exact hs

theorem LocalHorizontalSupport.dAlong {f : ScalarField 2}
    (hf : LocalHorizontalSupport f) (v : ℝ × Coord 2) :
    LocalHorizontalSupport (fun t X => JointCalculus.dAlong v (uncurry f) (t, X)) := by
  intro T hT
  obtain ⟨K, hK, hzero⟩ := hf (T + 1) (by linarith)
  refine ⟨K, hK, ?_⟩
  intro t ht X hX
  have ht' : ∀ᶠ q : ℝ × Coord 2 in 𝓝 (t, X), |q.1| < T + 1 :=
    (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).mem_nhds (by
      change |t| < T + 1
      linarith)
  have hX' : ∀ᶠ q : ℝ × Coord 2 in 𝓝 (t, X), q.2 ∉ K :=
    (hK.isClosed.isOpen_compl.preimage continuous_snd).mem_nhds hX
  have heq : uncurry f =ᶠ[𝓝 (t, X)] (fun _ => (0 : ℝ)) := by
    filter_upwards [ht', hX'] with q hq hqK
    exact hzero q.1 hq.le q.2 hqK
  have hd := (JointCalculus.eventuallyEq_dAlong v heq).eq_of_nhds
  simpa only [JointCalculus.dAlong, fderiv_const_apply, zero_apply] using hd

theorem LocalHorizontalSupport.spatialD {f : ScalarField 2}
    (hs : LocalHorizontalSupport f) (hf : ContDiff ℝ ∞ (uncurry f)) (i : Fin 2) :
    LocalHorizontalSupport (spatialD i f) := by
  have heq : VelocityDetection.spatialD i f = fun t X => JointCalculus.dAlong (0, Pi.single i 1) (uncurry f) (t, X) :=
    funext fun t => funext fun X => JointCalculus.spatialD_eq hf i t X
  rw [heq]
  exact hs.dAlong _

end VelocityDetection.TailSpace
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_TailSpaceToC0
attribute [-simp] _root_.OAI.VelocityDetection.HeatKernels.integral_kernel _root_.OAI.VelocityDetection.HeatKernels.integral_normal _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero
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

def toC0 (n : ℕ) : compatible n →L[ℝ] C₀(Coord n, ℝ) :=
  (ContinuousLinearMap.fst ℝ _ _).comp (compatible n).subtypeL

def toL1 (n : ℕ) : compatible n →L[ℝ] Lp ℝ 1 (volume : Measure (Coord n)) :=
  (ContinuousLinearMap.snd ℝ _ _).comp (compatible n).subtypeL

@[simp] theorem toC0_apply {n : ℕ} (f : compatible n) : toC0 n f = f.val.1 := rfl

@[simp] theorem toL1_apply {n : ℕ} (f : compatible n) : toL1 n f = f.val.2 := rfl

end VelocityDetection.TailSpace
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_TailJets
attribute [-simp] _root_.OAI.VelocityDetection.HeatKernels.integral_kernel _root_.OAI.VelocityDetection.HeatKernels.integral_normal _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero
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

abbrev Index (n a : ℕ) := Σ k : Fin (a + 1), Fin k.val → Fin n

abbrev Data (n a : ℕ) := Index n a → compatible n

def gradient {n a : ℕ} (J : Data n a) (k : Fin a)
    (w : Fin k.val → Fin n) (X : Coord n) : Coord n →L[ℝ] ℝ :=
  ∑ i : Fin n, (J ⟨k.succ, Fin.cons i w⟩).val.1 X • ContinuousLinearMap.proj i

@[simp] theorem gradient_zero {n a : ℕ} (k : Fin a)
    (w : Fin k.val → Fin n) (X : Coord n) : gradient (0 : Data n a) k w X = 0 := by
  simp [gradient]

@[simp] theorem gradient_add {n a : ℕ} (J K : Data n a) (k : Fin a)
    (w : Fin k.val → Fin n) (X : Coord n) :
    gradient (J + K) k w X = gradient J k w X + gradient K k w X := by
  simp [gradient, add_smul, Finset.sum_add_distrib]

@[simp] theorem gradient_smul {n a : ℕ} (c : ℝ) (J : Data n a) (k : Fin a)
    (w : Fin k.val → Fin n) (X : Coord n) :
    gradient (c • J) k w X = c • gradient J k w X := by
  simp [gradient, Finset.smul_sum, smul_smul]

def compatibleJets (n a : ℕ) : Submodule ℝ (Data n a) where
  carrier := {J | ∀ (k : Fin a) (w : Fin k.val → Fin n) (X : Coord n),
    HasFDerivAt (fun Y => (J ⟨k.castSucc, w⟩).val.1 Y) (gradient J k w X) X}
  zero_mem' := by
    intro k w X
    simpa using hasFDerivAt_const (c := (0 : ℝ)) X
  add_mem' := by
    intro J K hJ hK k w X
    rw [gradient_add]
    convert (hJ k w X).add (hK k w X) using 1
    all_goals try with_reducible_and_instances rfl
  smul_mem' := by
    intro c J hJ k w X
    rw [gradient_smul]
    convert (hJ k w X).const_smul c using 1
    all_goals try with_reducible_and_instances rfl

theorem gradient_sub {n a : ℕ} (J K : Data n a) (k : Fin a)
    (w : Fin k.val → Fin n) (X : Coord n) :
    gradient (J - K) k w X = gradient J k w X - gradient K k w X := by
  simp only [gradient, Pi.sub_apply, Submodule.coe_sub, Prod.fst_sub,
    ZeroAtInftyContinuousMap.sub_apply]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact sub_smul ((J ⟨k.succ, Fin.cons i w⟩).val.1 X)
    ((K ⟨k.succ, Fin.cons i w⟩).val.1 X)
    (ContinuousLinearMap.proj i : Coord n →L[ℝ] ℝ)

theorem norm_gradient_le {n a : ℕ} (J : Data n a) (k : Fin a)
    (w : Fin k.val → Fin n) (X : Coord n) :
    ‖gradient J k w X‖ ≤ (n : ℝ) * ‖J‖ := by
  apply (norm_sum_le _ _).trans
  calc
    ∑ i : Fin n, ‖(J ⟨k.succ, Fin.cons i w⟩).val.1 X •
        (ContinuousLinearMap.proj i : Coord n →L[ℝ] ℝ)‖ ≤ ∑ _i : Fin n, ‖J‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul]
      have he : ‖(J ⟨k.succ, Fin.cons i w⟩).val.1 X‖ ≤ ‖J‖ :=
        (BoundedContinuousFunction.norm_coe_le_norm (J ⟨k.succ, Fin.cons i w⟩).val.1.toBCF X).trans
          ((norm_fst_le (J ⟨k.succ, Fin.cons i w⟩).val).trans (norm_le_pi_norm J _))
      have hp : ‖(ContinuousLinearMap.proj i : Coord n →L[ℝ] ℝ)‖ ≤ 1 := by
        apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        intro v
        simpa using norm_le_pi_norm v i
      exact (mul_le_mul_of_nonneg_left hp (norm_nonneg _)).trans (by simpa using he)
    _ = (n : ℝ) * ‖J‖ := by simp

theorem gradient_tendstoUniformly {n a : ℕ} {F : ℕ → Data n a} {f : Data n a}
    (hF : Tendsto F atTop (𝓝 f)) (k : Fin a) (w : Fin k.val → Fin n) :
    TendstoUniformly (fun j X => gradient (F j) k w X) (gradient f k w) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hh := (Metric.tendsto_nhds.mp hF) (ε / (n + 1)) (div_pos hε hn)
  filter_upwards [hh] with j hj X
  rw [dist_comm, dist_eq_norm, ← gradient_sub]
  calc
    ‖gradient (F j - f) k w X‖ ≤ (n : ℝ) * ‖F j - f‖ := norm_gradient_le _ _ _ _
    _ ≤ ((n : ℝ) + 1) * ‖F j - f‖ := by gcongr; linarith
    _ < ((n : ℝ) + 1) * (ε / (n + 1)) := by
      apply mul_lt_mul_of_pos_left _ hn
      rw [@dist_eq_norm (Data n a) _ (F j) f] at hj
      exact hj
    _ = ε := mul_div_cancel₀ ε (ne_of_gt hn)

theorem component_tendstoUniformly {n a : ℕ} {F : ℕ → Data n a} {f : Data n a}
    (hF : Tendsto F atTop (𝓝 f)) (i : Index n a) :
    TendstoUniformly (fun j X => (F j i).val.1 X) (fun X => (f i).val.1 X) atTop := by
  apply ZeroAtInftyContinuousMap.tendsto_iff_tendstoUniformly.mp
  exact ((continuous_fst.comp continuous_subtype_val).tendsto (f i)).comp
    ((continuous_apply i).tendsto f |>.comp hF)

theorem compatibleJets_closed (n a : ℕ) : IsClosed (compatibleJets n a : Set (Data n a)) := by
  apply IsSeqClosed.isClosed
  intro F f hF hlim k w X
  exact hasFDerivAt_of_tendstoUniformly (gradient_tendstoUniformly hlim k w)
    (fun j Y => hF j k w Y)
    (fun Y => (component_tendstoUniformly hlim ⟨k.castSucc, w⟩).tendsto_at Y) X

instance instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets (n a : ℕ) : CompleteSpace (compatibleJets n a) :=
  (compatibleJets_closed n a).isComplete.completeSpace_coe

def entry {n a : ℕ} (J : compatibleJets n a) (k : ℕ) (hk : k ≤ a)
    (w : Fin k → Fin n) : compatible n := J.val ⟨⟨k, by omega⟩, w⟩

def value {n a : ℕ} (J : compatibleJets n a) : Coord n → ℝ :=
  fun X => (entry J 0 (Nat.zero_le a) Fin.elim0).val.1 X

def wordPartial {n : ℕ} : {k : ℕ} → (Fin k → Fin n) → (Coord n → ℝ) → Coord n → ℝ
  | 0, _, f => f
  | _ + 1, w, f => SpatialCalculus.partialD (w 0) (wordPartial (Fin.tail w) f)

@[simp] theorem wordPartial_nil {n : ℕ} (w : Fin 0 → Fin n) (f : Coord n → ℝ) :
    wordPartial w f = f := rfl

@[simp] theorem wordPartial_cons {n k : ℕ} (i : Fin n) (w : Fin k → Fin n)
    (f : Coord n → ℝ) : wordPartial (Fin.cons i w) f =
      SpatialCalculus.partialD i (wordPartial w f) := by simp [wordPartial]

theorem entry_hasFDerivAt {n a : ℕ} (J : compatibleJets n a) (k : ℕ) (hk : k < a)
    (w : Fin k → Fin n) (X : Coord n) :
    HasFDerivAt (fun Y => (entry J k hk.le w).val.1 Y)
      (gradient J.val ⟨k, hk⟩ w X) X := J.property ⟨k, hk⟩ w X

theorem entry_partialD {n a : ℕ} (J : compatibleJets n a) (k : ℕ) (hk : k < a)
    (w : Fin k → Fin n) (i : Fin n) (X : Coord n) :
    SpatialCalculus.partialD i (fun Y => (entry J k hk.le w).val.1 Y) X =
      (entry J (k + 1) (by omega) (Fin.cons i w)).val.1 X := by
  rw [SpatialCalculus.partialD_eq_fderiv i
    (fun Y => (entry_hasFDerivAt J k hk w Y).differentiableAt),
    (entry_hasFDerivAt J k hk w X).fderiv]
  classical
  simp [gradient, entry, ContinuousLinearMap.proj_apply, Pi.single_apply]

theorem entry_eq_wordPartial {n a : ℕ} (J : compatibleJets n a) (k : ℕ)
    (hk : k ≤ a) (w : Fin k → Fin n) :
    (fun X => (entry J k hk w).val.1 X) = wordPartial w (value J) := by
  induction k with
  | zero =>
    have hw : w = Fin.elim0 := by ext x; exact Fin.elim0 x
    subst w
    rfl
  | succ k ih =>
    have hka : k < a := by omega
    rw [← Fin.cons_self_tail w, wordPartial_cons]
    rw [← ih hka.le (Fin.tail w)]
    funext X
    exact (entry_partialD J k hka (Fin.tail w) (w 0) X).symm

theorem compatible_ext {n : ℕ} {f g : compatible n}
    (he : ∀ X, f.val.1 X = g.val.1 X) : f = g := by
  apply Subtype.ext
  apply Prod.ext
  · ext X; exact he X
  · apply Lp.ext
    filter_upwards [f.property, g.property] with X hf hg
    rw [hf, hg, he X]

theorem value_injective {n a : ℕ} : Function.Injective (@value n a) := by
  intro J K hjk
  apply Subtype.ext
  funext ⟨⟨k, hk⟩, w⟩
  apply compatible_ext
  intro X
  change (entry J k (by omega) w).val.1 X = (entry K k (by omega) w).val.1 X
  rw [congrFun (entry_eq_wordPartial J k (by omega) w) X,
    congrFun (entry_eq_wordPartial K k (by omega) w) X, hjk]

end VelocityDetection.TailSpace.Jets
end

noncomputable section
namespace VelocityDetection.TailSpace
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators

def translate {n : ℕ} (Y : Coord n) (v : compatible n) : compatible n :=
  ⟨(v.val.1.comp (Homeomorph.addRight Y).toCocompactMap,
    Lp.compMeasurePreserving (fun X => X + Y) (measurePreserving_add_right volume Y) v.val.2), by
    exact (Lp.coeFn_compMeasurePreserving v.val.2 (measurePreserving_add_right volume Y)).trans
      ((measurePreserving_add_right volume Y).quasiMeasurePreserving.ae v.property)⟩

@[simp] theorem translate_apply {n : ℕ} (Y : Coord n) (v : compatible n) (X : Coord n) :
    (translate Y v).val.1 X = v.val.1 (X + Y) := rfl

@[simp] theorem translate_zero {n : ℕ} (v : compatible n) : translate 0 v = v := by
  apply ext_fun
  intro X
  simp

@[simp] theorem translate_add {n : ℕ} (Y Z : Coord n) (v : compatible n) :
    translate (Y + Z) v = translate Y (translate Z v) := by
  apply ext_fun
  intro X
  simp [add_assoc]

theorem norm_translate_le {n : ℕ} (Y : Coord n) (v : compatible n) :
    ‖translate Y v‖ ≤ ‖v‖ := by
  change max ‖(translate Y v).val.1‖ ‖(translate Y v).val.2‖ ≤ ‖v.val‖
  apply max_le
  · change ‖(translate Y v).val.1.toBCF‖ ≤ ‖v.val‖
    apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
    intro X
    exact (BoundedContinuousFunction.norm_coe_le_norm v.val.1.toBCF (X + Y)).trans
      (norm_fst_le v.val)
  · exact (Lp.norm_compMeasurePreserving v.val.2 (measurePreserving_add_right volume Y)) ▸
      norm_snd_le v.val

@[simp] theorem norm_translate {n : ℕ} (Y : Coord n) (v : compatible n) :
    ‖translate Y v‖ = ‖v‖ := by
  apply le_antisymm (norm_translate_le _ _) 
  have he : translate (-Y) (translate Y v) = v := by
    rw [← translate_add, neg_add_cancel, translate_zero]
  simpa only [he] using norm_translate_le (-Y) (translate Y v)

theorem continuous_translate_C0 {n : ℕ} (v : C₀(Coord n, ℝ)) :
    Continuous (fun Y : Coord n => v.comp (Homeomorph.addRight Y).toCocompactMap) := by
  apply continuous_iff_continuousAt.mpr
  intro Y
  apply ZeroAtInftyContinuousMap.tendsto_iff_tendstoUniformly.mpr
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.mp
    (ZeroAtInftyContinuousMap.uniformContinuous v) ε hε
  filter_upwards [Metric.ball_mem_nhds Y hδ] with Z hZ X
  apply hd
  simpa [dist_comm] using hZ

theorem continuous_translate {n : ℕ} (v : compatible n) :
    Continuous (fun Y : Coord n => translate Y v) := by
  apply Continuous.subtype_mk
  apply Continuous.prodMk
  · exact continuous_translate_C0 v.val.1
  · apply Continuous.compMeasurePreservingLp continuous_const
      (ContinuousMap.continuous_of_continuous_uncurry
        (fun Y : Coord n => ⟨fun X => X + Y, continuous_id.add_const Y⟩) ?_)
      (fun Y => measurePreserving_add_right volume Y) (by simp)
    exact continuous_snd.add continuous_fst

end VelocityDetection.TailSpace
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

instance instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets (n a : ℕ) : NormedAddCommGroup (compatibleJets n a) := by
  exact @Submodule.normedAddCommGroup ℝ (Data n a) _ _ _ (compatibleJets n a)

instance instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets (n a : ℕ) : NormedSpace ℝ (compatibleJets n a) := by
  exact Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (E := Data n a) (compatibleJets n a)

def translate {n a : ℕ} (Y : Coord n) (J : compatibleJets n a) : compatibleJets n a :=
  ⟨fun i => TailSpace.translate Y (J.val i), by
    intro k w X
    have hh := (J.property k w (X + Y)).comp X ((hasFDerivAt_id X).add_const Y)
    simp only [ContinuousLinearMap.comp_id] at hh
    convert hh using 1 <;> rfl⟩

@[simp] theorem translate_entry {n a : ℕ} (Y : Coord n) (J : compatibleJets n a)
    (k : ℕ) (hk : k ≤ a) (w : Fin k → Fin n) :
    entry (translate Y J) k hk w = TailSpace.translate Y (entry J k hk w) := rfl

@[simp] theorem translate_value {n a : ℕ} (Y : Coord n) (J : compatibleJets n a)
    (X : Coord n) : value (translate Y J) X = value J (X + Y) := rfl

@[simp] theorem translate_zero {n a : ℕ} (J : compatibleJets n a) : translate 0 J = J := by
  apply value_injective
  funext X
  simp

@[simp] theorem translate_add {n a : ℕ} (Y Z : Coord n) (J : compatibleJets n a) :
    translate (Y + Z) J = translate Y (translate Z J) := by
  apply value_injective
  funext X
  simp [add_assoc]

@[simp] theorem norm_translate {n a : ℕ} (Y : Coord n) (J : compatibleJets n a) :
    ‖translate Y J‖ = ‖J‖ := by
  change ‖fun i => TailSpace.translate Y (J.val i)‖ = ‖J.val‖
  simp only [Pi.norm_def, nnnorm, TailSpace.norm_translate]

def translateLI {n a : ℕ} (Y : Coord n) : compatibleJets n a →ₗᵢ[ℝ] compatibleJets n a where
  toFun := translate Y
  map_add' := by
    intro J K
    apply value_injective
    rfl
  map_smul' := by
    intro c J
    apply value_injective
    rfl
  norm_map' := norm_translate Y

theorem continuous_translate {n a : ℕ} (J : compatibleJets n a) :
    Continuous (fun Y : Coord n => translate Y J) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  exact TailSpace.continuous_translate (J.val i)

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

def evaluate {n a : ℕ} (X : Coord n) : compatibleJets n a →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun J => value J X
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
    1 (by
      intro J
      have hb := BoundedContinuousFunction.norm_coe_le_norm
        (entry J 0 (Nat.zero_le a) Fin.elim0).val.1.toBCF X
      change ‖value J X‖ ≤ 1 * ‖J.val‖
      rw [one_mul]
      convert hb.trans ((norm_fst_le _).trans (norm_le_pi_norm J.val _)) using 1
      all_goals try with_reducible_and_instances rfl
      rfl)

@[simp] theorem evaluate_apply {n a : ℕ} (X : Coord n) (J : compatibleJets n a) :
    evaluate X J = value J X := rfl

theorem integrable_average {n a : ℕ} {k : Coord n → ℝ} (hk : Integrable k)
    (s : ℝ) (J : compatibleJets n a) :
    Integrable (fun Y => k Y • translate (s • Y) J) := by
  let : SecondCountableTopologyEither (Coord n) (compatibleJets n a) :=
    secondCountableTopologyEither_of_left _ _
  have hs : Continuous (fun Y : Coord n => s • Y) := continuous_id.const_smul s
  have ht : Continuous (fun Y : Coord n => translate (s • Y) J) :=
    (continuous_translate J).comp hs
  have hm : AEStronglyMeasurable (fun Y : Coord n => translate (s • Y) J) volume :=
    ht.aestronglyMeasurable
  apply (hk.norm.mul_const ‖J‖).mono'
  · exact hk.aestronglyMeasurable.smul hm
  · filter_upwards [] with Y
    simp only [norm_smul, norm_translate, le_refl]

def average {n a : ℕ} (k : Coord n → ℝ) (s : ℝ) (J : compatibleJets n a) :
    compatibleJets n a := ∫ Y, k Y • translate (s • Y) J

theorem norm_average_le {n a : ℕ} {k : Coord n → ℝ} (_hk : Integrable k)
    (s : ℝ) (J : compatibleJets n a) :
    ‖average k s J‖ ≤ (∫ Y, ‖k Y‖) * ‖J‖ := by
  calc
    ‖average k s J‖ ≤ ∫ Y, ‖k Y • translate (s • Y) J‖ := norm_integral_le_integral_norm _
    _ = (∫ Y, ‖k Y‖) * ‖J‖ := by
      simp only [norm_smul, norm_translate]
      exact integral_mul_const ‖J‖ (fun Y => ‖k Y‖)

end VelocityDetection.TailSpace.Jets
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_TailConvolution
attribute [-simp] _root_.OAI.VelocityDetection.HeatKernels.integral_kernel _root_.OAI.VelocityDetection.HeatKernels.integral_normal _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero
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

def averageL {n a : ℕ} {k : Coord n → ℝ} (hk : Integrable k) (s : ℝ) :
    compatibleJets n a →L[ℝ] compatibleJets n a :=
  LinearMap.mkContinuous
    { toFun := average k s
      map_add' := by
        intro J K
        simp only [average, show ∀ Y, translate (s • Y) (J + K) =
          translate (s • Y) J + translate (s • Y) K from fun Y => (translateLI (s • Y)).map_add J K,
          smul_add]
        exact integral_add (integrable_average hk s J) (integrable_average hk s K)
      map_smul' := by
        intro c J
        simp only [average, show ∀ Y, translate (s • Y) (c • J) =
          c • translate (s • Y) J from fun Y => (translateLI (s • Y)).map_smul c J,
          smul_comm (k _) c]
        exact integral_smul c _ }
    (∫ Y, ‖k Y‖) (norm_average_le hk s)

@[simp] theorem averageL_apply {n a : ℕ} {k : Coord n → ℝ} (hk : Integrable k)
    (s : ℝ) (J : compatibleJets n a) : averageL hk s J = average k s J := rfl

@[simp] theorem average_zero_scale {n a : ℕ} (k : Coord n → ℝ)
    (J : compatibleJets n a) : average k 0 J = (∫ Y, k Y) • J := by
  simp only [average, zero_smul, translate_zero, integral_smul_const]

end VelocityDetection.TailSpace.Jets
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_TailSpaceConvolveRescale
attribute [-simp] _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero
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

def heat {a : ℕ} (ν t : ℝ) : compatibleJets 2 a →L[ℝ] compatibleJets 2 a :=
  averageL (integrable_normal 2) (-Real.sqrt (2 * ν * t))

@[simp] theorem heat_zero {a : ℕ} (ν : ℝ) (J : compatibleJets 2 a) : heat ν 0 J = J := by
  simp [heat, averageL_apply, average_zero_scale]

end VelocityDetection.TailSpace.Jets
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_TailSpaceIntegrableCompatible
attribute [-simp] _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero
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
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology

theorem integrable_compatible {n : ℕ} (v : compatible n) :
    Integrable (fun X => v.val.1 X) := (L1.integrable_coeFn v.val.2).congr v.property

theorem norm_compatible_apply_le {n : ℕ} (v : compatible n) (X : Coord n) :
    ‖v.val.1 X‖ ≤ ‖v‖ :=
  (BoundedContinuousFunction.norm_coe_le_norm v.val.1.toBCF X).trans (norm_fst_le v.val)

theorem integrable_mul {n : ℕ} (v w : compatible n) :
    Integrable (fun X => v.val.1 X * w.val.1 X) :=
  (integrable_compatible w).bdd_mul v.val.1.continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall (norm_compatible_apply_le v))

def mul {n : ℕ} (v w : compatible n) : compatible n :=
  ⟨(v.val.1 * w.val.1,
    (memLp_one_iff_integrable.mpr (integrable_mul v w)).toLp (fun X => v.val.1 X * w.val.1 X)),
    (memLp_one_iff_integrable.mpr (integrable_mul v w)).coeFn_toLp⟩

@[simp] theorem mul_apply {n : ℕ} (v w : compatible n) (X : Coord n) :
    (mul v w).val.1 X = v.val.1 X * w.val.1 X := rfl

theorem integral_norm_eq {n : ℕ} (v : compatible n) :
    (∫ X, ‖v.val.1 X‖) = ‖v.val.2‖ := by
  rw [L1.norm_eq_integral_norm]
  have hv : (fun X => v.val.2 X) =ᵐ[volume] (fun X => v.val.1 X) := v.property
  exact integral_congr_ae (hv.symm.fun_comp norm)

theorem norm_mul_le {n : ℕ} (v w : compatible n) : ‖mul v w‖ ≤ ‖v‖ * ‖w‖ := by
  change max ‖(mul v w).val.1‖ ‖(mul v w).val.2‖ ≤ _
  apply max_le
  · change ‖(mul v w).val.1.toBCF‖ ≤ _
    apply (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg v) (norm_nonneg w))).mpr
    intro X
    change ‖v.val.1 X * w.val.1 X‖ ≤ ‖v‖ * ‖w‖
    rw [norm_mul]
    exact mul_le_mul (norm_compatible_apply_le v X) (norm_compatible_apply_le w X)
      (norm_nonneg _) (norm_nonneg v)
  · rw [← integral_norm_eq]
    calc
      (∫ X, ‖(mul v w).val.1 X‖) ≤ ∫ X, ‖v‖ * ‖w.val.1 X‖ := by
        apply integral_mono (integrable_mul v w).norm ((integrable_compatible w).norm.const_mul _)
        intro X
        change ‖v.val.1 X * w.val.1 X‖ ≤ ‖v‖ * ‖w.val.1 X‖
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (norm_compatible_apply_le v X) (norm_nonneg _)
      _ = ‖v‖ * ‖w.val.2‖ := by rw [integral_const_mul, integral_norm_eq]
      _ ≤ ‖v‖ * ‖w‖ := mul_le_mul_of_nonneg_left (norm_snd_le w.val) (norm_nonneg v)

end VelocityDetection.TailSpace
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

def restrict {n a b : ℕ} (hab : a ≤ b) (J : compatibleJets n b) : compatibleJets n a :=
  ⟨fun ⟨k, w⟩ => entry J k.val (by omega) w, by
    intro k w X
    exact J.property ⟨k.val, by omega⟩ w X⟩

@[simp] theorem restrict_entry {n a b : ℕ} (hab : a ≤ b) (J : compatibleJets n b)
    (k : ℕ) (hk : k ≤ a) (w : Fin k → Fin n) :
    entry (restrict hab J) k hk w = entry J k (hk.trans hab) w := rfl

@[simp] theorem restrict_value {n a b : ℕ} (hab : a ≤ b) (J : compatibleJets n b) :
    value (restrict hab J) = value J := rfl

theorem norm_restrict_le {n a b : ℕ} (hab : a ≤ b) (J : compatibleJets n b) :
    ‖restrict hab J‖ ≤ ‖J‖ := by
  change ‖(restrict hab J).val‖ ≤ ‖J.val‖
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg J.val)).mpr
  intro ⟨k,w⟩
  exact norm_le_pi_norm J.val _

def restrictL {n a b : ℕ} (hab : a ≤ b) : compatibleJets n b →L[ℝ] compatibleJets n a :=
  LinearMap.mkContinuous
    { toFun := restrict hab
      map_add' := by intros; apply value_injective; rfl
      map_smul' := by intros; apply value_injective; rfl }
    1 (fun J => by simpa using norm_restrict_le hab J)

theorem init_cons {α : Type*} {k : ℕ} (i : α) (w : Fin (k + 1) → α) :
    Fin.init (Fin.cons (α := fun _ => α) i w) = Fin.cons (α := fun _ => α) i (Fin.init w) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [Fin.init]
  · simp [Fin.init]

theorem snoc_cons {α : Type*} {k : ℕ} (i j : α) (w : Fin k → α) :
    Fin.snoc (α := fun _ => α) (Fin.cons (α := fun _ => α) i w) j =
      Fin.cons (α := fun _ => α) i (Fin.snoc (α := fun _ => α) w j) := by
  funext l
  refine Fin.lastCases ?_ (fun l => ?_) l
  · simp
  · refine Fin.cases ?_ (fun l => ?_) l
    · simp
    · rw [Fin.snoc_castSucc, Fin.cons_succ, ← Fin.succ_castSucc,
        Fin.cons_succ, Fin.snoc_castSucc]

def differentiate {n a : ℕ} (i : Fin n) (J : compatibleJets n (a + 1)) : compatibleJets n a :=
  ⟨fun ⟨k,w⟩ => entry J (k.val + 1) (by omega) (Fin.snoc w i), by
    intro k w X
    have hh := J.property ⟨k.val + 1, by omega⟩ (Fin.snoc w i) X
    convert hh using 1
    · rfl
    · unfold gradient
      apply Finset.sum_congr rfl
      intro j _
      simp only [entry, snoc_cons]
      rfl⟩

@[simp] theorem differentiate_entry {n a : ℕ} (i : Fin n) (J : compatibleJets n (a + 1))
    (k : ℕ) (hk : k ≤ a) (w : Fin k → Fin n) :
    entry (differentiate i J) k hk w = entry J (k + 1) (by omega) (Fin.snoc w i) := rfl

theorem norm_differentiate_le {n a : ℕ} (i : Fin n) (J : compatibleJets n (a + 1)) :
    ‖differentiate i J‖ ≤ ‖J‖ := by
  change ‖(differentiate i J).val‖ ≤ ‖J.val‖
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg J.val)).mpr
  intro ⟨k,w⟩
  exact norm_le_pi_norm J.val _

def differentiateL {n a : ℕ} (i : Fin n) :
    compatibleJets n (a + 1) →L[ℝ] compatibleJets n a :=
  LinearMap.mkContinuous
    { toFun := differentiate i
      map_add' := by intros; apply Subtype.ext; rfl
      map_smul' := by intros; apply Subtype.ext; rfl }
    1 (fun J => by simpa using norm_differentiate_le i J)

def glueData {n a : ℕ} (v : compatible n) (D : Fin n → compatibleJets n a) : Data n (a + 1) :=
  fun ⟨⟨k, hk⟩, w⟩ => match k, hk, w with
    | 0, _, _ => v
    | k + 1, hk, w => entry (D (w (Fin.last k))) k (by omega) (Fin.init w)

def firstGradient {n a : ℕ} (D : Fin n → compatibleJets n a) (X : Coord n) : Coord n →L[ℝ] ℝ :=
  ∑ i : Fin n, value (D i) X • ContinuousLinearMap.proj i

def glue {n a : ℕ} (v : compatible n) (D : Fin n → compatibleJets n a)
    (hd : ∀ X, HasFDerivAt (fun Y => v.val.1 Y) (firstGradient D X) X) :
    compatibleJets n (a + 1) :=
  ⟨glueData v D, by
    intro ⟨k,hk⟩ w X
    cases k with
    | zero =>
      have hw : w = Fin.elim0 := by ext j; exact Fin.elim0 j
      subst w
      convert hd X using 1
      · rfl
      · unfold gradient firstGradient
        apply Finset.sum_congr rfl
        intro i _
        change (entry (D i) 0 (Nat.zero_le a)
          (Fin.init (Fin.cons (α := fun _ => Fin n) i Fin.elim0))).val.1 X •
            ContinuousLinearMap.proj i = _
        have he : Fin.init (Fin.cons (α := fun _ => Fin n) i Fin.elim0) = Fin.elim0 := by
          ext j; exact Fin.elim0 j
        rw [he]
        rfl
    | succ k =>
      have hh := entry_hasFDerivAt (D (w (Fin.last k))) k (by omega) (Fin.init w) X
      convert hh using 1
      · rfl
      · unfold gradient
        apply Finset.sum_congr rfl
        intro i _
        simp [glueData, entry, init_cons]⟩

@[simp] theorem glue_value {n a : ℕ} (v : compatible n) (D : Fin n → compatibleJets n a)
    (hd : ∀ X, HasFDerivAt (fun Y => v.val.1 Y) (firstGradient D X) X) :
    value (glue v D hd) = (fun X => v.val.1 X) := rfl

theorem norm_glue_le {n a : ℕ} (v : compatible n) (D : Fin n → compatibleJets n a)
    (hd : ∀ X, HasFDerivAt (fun Y => v.val.1 Y) (firstGradient D X) X)
    {B : ℝ} (hB : 0 ≤ B) (hv : ‖v‖ ≤ B) (hD : ∀ i, ‖D i‖ ≤ B) :
    ‖glue v D hd‖ ≤ B := by
  change ‖(glue v D hd).val‖ ≤ B
  apply (pi_norm_le_iff_of_nonneg hB).mpr
  intro ⟨⟨k,hk⟩,w⟩
  cases k with
  | zero => exact hv
  | succ k => exact (norm_le_pi_norm (D (w (Fin.last k))).val _).trans (hD _)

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

@[simp] theorem value_add {n a : ℕ} (J K : compatibleJets n a) :
    value (J + K) = value J + value K := rfl

@[simp] theorem value_smul {n a : ℕ} (c : ℝ) (J : compatibleJets n a) :
    value (c • J) = c • value J := rfl

def ofValue {n : ℕ} (v : compatible n) : compatibleJets n 0 :=
  ⟨fun _ => v, by intro k; exact Fin.elim0 k⟩

@[simp] theorem value_ofValue {n : ℕ} (v : compatible n) :
    value (ofValue v) = (fun X => v.val.1 X) := rfl

theorem norm_ofValue_le {n : ℕ} (v : compatible n) : ‖ofValue v‖ ≤ ‖v‖ := by
  change ‖(ofValue v).val‖ ≤ ‖v‖
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr
  intro i
  exact le_rfl

theorem norm_entry_le {n a : ℕ} (J : compatibleJets n a) (k : ℕ) (hk : k ≤ a)
    (w : Fin k → Fin n) : ‖entry J k hk w‖ ≤ ‖J‖ := norm_le_pi_norm J.val _

theorem hasFDerivAt_value {n a : ℕ} (J : compatibleJets n (a + 1)) (X : Coord n) :
    HasFDerivAt (value J) (firstGradient (fun i => differentiate i J) X) X := by
  have hh := entry_hasFDerivAt J 0 (by omega) Fin.elim0 X
  refine hh.congr_fderiv (Eq.symm ?_)
  · unfold firstGradient gradient
    apply Finset.sum_congr rfl
    intro i _
    have he : Fin.snoc (α := fun _ => Fin n) Fin.elim0 i =
        Fin.cons (α := fun _ => Fin n) i Fin.elim0 := by
      funext j
      fin_cases j
      rfl
    change (entry J 1 (by omega) (Fin.snoc Fin.elim0 i)).val.1 X •
      ContinuousLinearMap.proj i = (entry J 1 (by omega) (Fin.cons i Fin.elim0)).val.1 X •
      ContinuousLinearMap.proj i
    rw [he]

theorem exists_product {n : ℕ} (a : ℕ) (J K : compatibleJets n a) :
    ∃ L : compatibleJets n a, value L = value J * value K ∧
      ‖L‖ ≤ (2 : ℝ)^a * ‖J‖ * ‖K‖ := by
  induction a with
  | zero =>
    let v := TailSpace.mul (entry J 0 (by omega) Fin.elim0) (entry K 0 (by omega) Fin.elim0)
    refine ⟨ofValue v, rfl, ?_⟩
    calc
      ‖ofValue v‖ ≤ ‖v‖ := norm_ofValue_le v
      _ ≤ ‖entry J 0 (by omega) Fin.elim0‖ * ‖entry K 0 (by omega) Fin.elim0‖ :=
        TailSpace.norm_mul_le _ _
      _ ≤ ‖J‖ * ‖K‖ := mul_le_mul (norm_entry_le J 0 (by omega) Fin.elim0)
        (norm_entry_le K 0 (by omega) Fin.elim0)
          (norm_nonneg (entry K 0 (by omega) Fin.elim0)) (norm_nonneg J)
      _ = _ := by simp
  | succ a ih =>
    let Jr := restrict (Nat.le_succ a) J
    let Kr := restrict (Nat.le_succ a) K
    choose L hL hLn using (fun i : Fin n => ih (differentiate i J) Kr)
    choose M hM hMn using (fun i : Fin n => ih Jr (differentiate i K))
    let D := fun i : Fin n => L i + M i
    let v := TailSpace.mul (entry J 0 (by omega) Fin.elim0) (entry K 0 (by omega) Fin.elim0)
    have hd (X : Coord n) : HasFDerivAt (fun Y => v.val.1 Y) (firstGradient D X) X := by
      have hp := (hasFDerivAt_value J X).mul (hasFDerivAt_value K X)
      convert hp using 1 <;> first | (with_reducible_and_instances rfl) | (try rfl)
      unfold firstGradient
      simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      change value (L i + M i) X • ContinuousLinearMap.proj i = _
      rw [value_add, Pi.add_apply, hL i, hM i]
      simp only [Pi.mul_apply, Jr, Kr, restrict_value, smul_smul, ← add_smul]
      congr 1
      ring
    have hnn : 0 ≤ (2 : ℝ)^a := by positivity
    have hJL (i : Fin n) : ‖L i‖ ≤ (2 : ℝ)^a * ‖J‖ * ‖K‖ := by
      apply (hLn i).trans
      exact mul_le_mul (mul_le_mul_of_nonneg_left (norm_differentiate_le i J) hnn)
        (norm_restrict_le (Nat.le_succ a) K) (norm_nonneg Kr)
        (mul_nonneg hnn (norm_nonneg J))
    have hKM (i : Fin n) : ‖M i‖ ≤ (2 : ℝ)^a * ‖J‖ * ‖K‖ := by
      apply (hMn i).trans
      exact mul_le_mul (mul_le_mul_of_nonneg_left (norm_restrict_le (Nat.le_succ a) J) hnn)
        (norm_differentiate_le i K) (norm_nonneg (differentiate i K))
        (mul_nonneg hnn (norm_nonneg J))
    refine ⟨glue v D hd, rfl, norm_glue_le v D hd (by positivity) ?_ ?_⟩
    · calc
        ‖v‖ ≤ ‖entry J 0 (by omega) Fin.elim0‖ * ‖entry K 0 (by omega) Fin.elim0‖ :=
          TailSpace.norm_mul_le _ _
        _ ≤ ‖J‖ * ‖K‖ := mul_le_mul (norm_entry_le J 0 (by omega) Fin.elim0)
          (norm_entry_le K 0 (by omega) Fin.elim0)
          (norm_nonneg (entry K 0 (by omega) Fin.elim0)) (norm_nonneg J)
        _ ≤ (2 : ℝ)^(a + 1) * ‖J‖ * ‖K‖ := by
          have hp : (1 : ℝ) ≤ 2^(a + 1) := one_le_pow₀ (by norm_num)
          nlinarith [mul_nonneg (norm_nonneg J) (norm_nonneg K)]
    · intro i
      calc
        ‖D i‖ ≤ ‖L i‖ + ‖M i‖ := norm_add_le _ _
        _ ≤ (2 : ℝ)^a * ‖J‖ * ‖K‖ + (2 : ℝ)^a * ‖J‖ * ‖K‖ := add_le_add (hJL i) (hKM i)
        _ = _ := by rw [pow_succ]; ring

def product {n a : ℕ} (J K : compatibleJets n a) : compatibleJets n a :=
  (exists_product a J K).choose

@[simp] theorem value_product {n a : ℕ} (J K : compatibleJets n a) :
    value (product J K) = value J * value K := (exists_product a J K).choose_spec.1

theorem norm_product_le {n a : ℕ} (J K : compatibleJets n a) :
    ‖product J K‖ ≤ (2 : ℝ)^a * ‖J‖ * ‖K‖ := (exists_product a J K).choose_spec.2

def productLinear (n a : ℕ) : compatibleJets n a →ₗ[ℝ]
    compatibleJets n a →ₗ[ℝ] compatibleJets n a :=
  { toFun := fun J =>
      { toFun := product J
        map_add' := by
          intro K L; apply value_injective
          simp only [value_product, value_add, mul_add]
        map_smul' := by
          intro c K; apply value_injective
          ext X
          simp [value_product, mul_left_comm] }
    map_add' := by
      intro J K
      apply LinearMap.ext
      intro L
      apply value_injective
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
        value_product, value_add, add_mul]
    map_smul' := by
      intro c J
      apply LinearMap.ext
      intro K
      apply value_injective
      ext X
      simp [value_product, mul_assoc] }

def productL (n a : ℕ) : compatibleJets n a →L[ℝ]
    compatibleJets n a →L[ℝ] compatibleJets n a :=
  (productLinear n a).mkContinuous₂ (2^a) (norm_product_le (n := n) (a := a))

@[simp] theorem productL_apply {n a : ℕ} (J K : compatibleJets n a) :
    productL n a J K = product J K := rfl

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
open HeatKernels SpatialCalculus

def heatGradient {a : ℕ} (ν t : ℝ) (i : Fin 2) :
    compatibleJets 2 a →L[ℝ] compatibleJets 2 a :=
  -(Real.sqrt (2 * ν * t))⁻¹ •
    averageL (a := a) (integrable_momentKernel i) (-Real.sqrt (2 * ν * t))

end VelocityDetection.TailSpace.Jets
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_PeriodicJets
attribute [-simp] _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply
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

abbrev Index (n a : ℕ) := Σ k : Fin (a + 1), Fin k.val → Fin n

abbrev Data (n a : ℕ) := Index n a → compatible n

def gradient {n a : ℕ} (J : Data n a) (k : Fin a)
    (w : Fin k.val → Fin n) (X : Coord n) : Coord n →L[ℝ] ℝ :=
  ∑ i : Fin n, realLift (J ⟨k.succ, Fin.cons i w⟩) X • ContinuousLinearMap.proj i

@[simp] theorem gradient_zero {n a : ℕ} (k : Fin a)
    (w : Fin k.val → Fin n) (X : Coord n) : gradient (0 : Data n a) k w X = 0 := by
  simp [gradient]

@[simp] theorem gradient_add {n a : ℕ} (J K : Data n a) (k : Fin a)
    (w : Fin k.val → Fin n) (X : Coord n) :
    gradient (J + K) k w X = gradient J k w X + gradient K k w X := by
  simp [gradient, add_smul, Finset.sum_add_distrib]

@[simp] theorem gradient_smul {n a : ℕ} (c : ℝ) (J : Data n a) (k : Fin a)
    (w : Fin k.val → Fin n) (X : Coord n) :
    gradient (c • J) k w X = c • gradient J k w X := by
  simp [gradient, Finset.smul_sum, smul_smul]

def compatibleJets (n a : ℕ) : Submodule ℝ (Data n a) where
  carrier := {J | ∀ (k : Fin a) (w : Fin k.val → Fin n) (X : Coord n),
    HasFDerivAt (fun Y => realLift (J ⟨k.castSucc, w⟩) Y) (gradient J k w X) X}
  zero_mem' := by
    intro k w X
    simpa using hasFDerivAt_const (c := (0 : ℝ)) X
  add_mem' := by
    intro J K hJ hK k w X
    rw [gradient_add]
    convert (hJ k w X).add (hK k w X) using 1; all_goals first | rfl | (funext Y; rfl) | (funext Y; simp)
  smul_mem' := by
    intro c J hJ k w X
    rw [gradient_smul]
    convert (hJ k w X).const_smul c using 1; all_goals first | rfl | (funext Y; rfl) | (funext Y; simp)

theorem gradient_sub {n a : ℕ} (J K : Data n a) (k : Fin a)
    (w : Fin k.val → Fin n) (X : Coord n) :
    gradient (J - K) k w X = gradient J k w X - gradient K k w X := by
  simp only [gradient, Pi.sub_apply, realLift_sub, BoundedContinuousFunction.sub_apply]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact sub_smul (realLift (J ⟨k.succ, Fin.cons i w⟩) X)
    (realLift (K ⟨k.succ, Fin.cons i w⟩) X)
    (ContinuousLinearMap.proj i : Coord n →L[ℝ] ℝ)

theorem norm_gradient_le {n a : ℕ} (J : Data n a) (k : Fin a)
    (w : Fin k.val → Fin n) (X : Coord n) :
    ‖gradient J k w X‖ ≤ (n : ℝ) * ‖J‖ := by
  apply (norm_sum_le _ _).trans
  calc
    ∑ i : Fin n, ‖realLift (J ⟨k.succ, Fin.cons i w⟩) X •
        (ContinuousLinearMap.proj i : Coord n →L[ℝ] ℝ)‖ ≤ ∑ _i : Fin n, ‖J‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul]
      have he : ‖realLift (J ⟨k.succ, Fin.cons i w⟩) X‖ ≤ ‖J‖ :=
        (BoundedContinuousFunction.norm_coe_le_norm (realLift (J ⟨k.succ, Fin.cons i w⟩)) X).trans
          (by simpa using (norm_le_pi_norm J ⟨k.succ, Fin.cons i w⟩))
      have hp : ‖(ContinuousLinearMap.proj i : Coord n →L[ℝ] ℝ)‖ ≤ 1 := by
        apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        intro v
        simpa using norm_le_pi_norm v i
      exact (mul_le_mul_of_nonneg_left hp (norm_nonneg _)).trans (by simpa using he)
    _ = (n : ℝ) * ‖J‖ := by simp

theorem gradient_tendstoUniformly {n a : ℕ} {F : ℕ → Data n a} {f : Data n a}
    (hF : Tendsto F atTop (𝓝 f)) (k : Fin a) (w : Fin k.val → Fin n) :
    TendstoUniformly (fun j X => gradient (F j) k w X) (gradient f k w) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hh := (Metric.tendsto_nhds.mp hF) (ε / (n + 1)) (div_pos hε hn)
  filter_upwards [hh] with j hj X
  rw [dist_comm, dist_eq_norm, ← gradient_sub]
  calc
    ‖gradient (F j - f) k w X‖ ≤ (n : ℝ) * ‖F j - f‖ := norm_gradient_le _ _ _ _
    _ ≤ ((n : ℝ) + 1) * ‖F j - f‖ := by gcongr; linarith
    _ < ((n : ℝ) + 1) * (ε / (n + 1)) := by
      apply mul_lt_mul_of_pos_left _ hn
      rw [@dist_eq_norm (Data n a) _ (F j) f] at hj
      exact hj
    _ = ε := mul_div_cancel₀ ε (ne_of_gt hn)

theorem component_tendstoUniformly {n a : ℕ} {F : ℕ → Data n a} {f : Data n a}
    (hF : Tendsto F atTop (𝓝 f)) (i : Index n a) :
    TendstoUniformly (fun j X => realLift (F j i) X) (fun X => realLift (f i) X) atTop := by
  apply BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp
  exact (realLiftLI.continuous.tendsto (f i)).comp
    ((continuous_apply i).tendsto f |>.comp hF)

theorem compatibleJets_closed (n a : ℕ) : IsClosed (compatibleJets n a : Set (Data n a)) := by
  apply IsSeqClosed.isClosed
  intro F f hF hlim k w X
  exact hasFDerivAt_of_tendstoUniformly (gradient_tendstoUniformly hlim k w)
    (fun j Y => hF j k w Y)
    (fun Y => (component_tendstoUniformly hlim ⟨k.castSucc, w⟩).tendsto_at Y) X

instance instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets (n a : ℕ) : CompleteSpace (compatibleJets n a) :=
  (compatibleJets_closed n a).isComplete.completeSpace_coe

def entry {n a : ℕ} (J : compatibleJets n a) (k : ℕ) (hk : k ≤ a)
    (w : Fin k → Fin n) : compatible n := J.val ⟨⟨k, by omega⟩, w⟩

def value {n a : ℕ} (J : compatibleJets n a) : Coord n → ℝ :=
  fun X => realLift (entry J 0 (Nat.zero_le a) Fin.elim0) X

def wordPartial {n : ℕ} : {k : ℕ} → (Fin k → Fin n) → (Coord n → ℝ) → Coord n → ℝ
  | 0, _, f => f
  | _k + 1, w, f => SpatialCalculus.partialD (w 0) (wordPartial (Fin.tail w) f)

@[simp] theorem wordPartial_nil {n : ℕ} (w : Fin 0 → Fin n) (f : Coord n → ℝ) :
    wordPartial w f = f := rfl

@[simp] theorem wordPartial_cons {n k : ℕ} (i : Fin n) (w : Fin k → Fin n)
    (f : Coord n → ℝ) : wordPartial (Fin.cons i w) f =
      SpatialCalculus.partialD i (wordPartial w f) := by simp [wordPartial]

theorem entry_hasFDerivAt {n a : ℕ} (J : compatibleJets n a) (k : ℕ) (hk : k < a)
    (w : Fin k → Fin n) (X : Coord n) :
    HasFDerivAt (fun Y => realLift (entry J k hk.le w) Y)
      (gradient J.val ⟨k, hk⟩ w X) X := J.property ⟨k, hk⟩ w X

theorem entry_partialD {n a : ℕ} (J : compatibleJets n a) (k : ℕ) (hk : k < a)
    (w : Fin k → Fin n) (i : Fin n) (X : Coord n) :
    SpatialCalculus.partialD i (fun Y => realLift (entry J k hk.le w) Y) X =
      realLift (entry J (k + 1) (by omega) (Fin.cons i w)) X := by
  rw [SpatialCalculus.partialD_eq_fderiv i
    (fun Y => (entry_hasFDerivAt J k hk w Y).differentiableAt),
    (entry_hasFDerivAt J k hk w X).fderiv]
  classical
  simp [gradient, entry, ContinuousLinearMap.proj_apply, Pi.single_apply]

theorem entry_eq_wordPartial {n a : ℕ} (J : compatibleJets n a) (k : ℕ)
    (hk : k ≤ a) (w : Fin k → Fin n) :
    (fun X => realLift (entry J k hk w) X) = wordPartial w (value J) := by
  induction k with
  | zero =>
    have hw : w = Fin.elim0 := by ext x; exact Fin.elim0 x
    subst w
    rfl
  | succ k ih =>
    have hka : k < a := by omega
    rw [← Fin.cons_self_tail w, wordPartial_cons]
    rw [← ih hka.le (Fin.tail w)]
    funext X
    exact (entry_partialD J k hka (Fin.tail w) (w 0) X).symm

theorem compatible_ext {n : ℕ} {f g : compatible n}
    (he : ∀ X, realLift f X = realLift g X) : f = g := ext_fun he

theorem value_injective {n a : ℕ} : Function.Injective (@value n a) := by
  intro J K hjk
  apply Subtype.ext
  funext ⟨⟨k, hk⟩, w⟩
  apply compatible_ext
  intro X
  change realLift (entry J k (by omega) w) X = realLift (entry K k (by omega) w) X
  rw [congrFun (entry_eq_wordPartial J k (by omega) w) X,
    congrFun (entry_eq_wordPartial K k (by omega) w) X, hjk]

instance instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets (n a : ℕ) : NormedAddCommGroup (compatibleJets n a) := by
  exact @Submodule.normedAddCommGroup ℝ (Data n a) _ _ _ (compatibleJets n a)

instance instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets (n a : ℕ) : NormedSpace ℝ (compatibleJets n a) := by
  exact Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (E := Data n a) (compatibleJets n a)

def translate {n a : ℕ} (Y : Coord n) (J : compatibleJets n a) : compatibleJets n a :=
  ⟨fun i => PeriodicSpace.translate Y (J.val i), by
    intro k w X
    have hh := (J.property k w (X + Y)).comp X ((hasFDerivAt_id X).add_const Y)
    simp only [ContinuousLinearMap.comp_id] at hh
    convert hh using 1 <;> rfl⟩

@[simp] theorem translate_entry {n a : ℕ} (Y : Coord n) (J : compatibleJets n a)
    (k : ℕ) (hk : k ≤ a) (w : Fin k → Fin n) :
    entry (translate Y J) k hk w = PeriodicSpace.translate Y (entry J k hk w) := rfl

@[simp] theorem translate_value {n a : ℕ} (Y : Coord n) (J : compatibleJets n a)
    (X : Coord n) : value (translate Y J) X = value J (X + Y) := rfl

@[simp] theorem translate_zero {n a : ℕ} (J : compatibleJets n a) : translate 0 J = J := by
  apply value_injective
  funext X
  simp

@[simp] theorem translate_add {n a : ℕ} (Y Z : Coord n) (J : compatibleJets n a) :
    translate (Y + Z) J = translate Y (translate Z J) := by
  apply value_injective
  funext X
  simp [add_assoc]

@[simp] theorem norm_translate {n a : ℕ} (Y : Coord n) (J : compatibleJets n a) :
    ‖translate Y J‖ = ‖J‖ := by
  change ‖fun i => PeriodicSpace.translate Y (J.val i)‖ = ‖J.val‖
  simp only [Pi.norm_def, nnnorm, PeriodicSpace.norm_translate]

def translateLI {n a : ℕ} (Y : Coord n) : compatibleJets n a →ₗᵢ[ℝ] compatibleJets n a where
  toFun := translate Y
  map_add' := by
    intro J K
    apply value_injective
    rfl
  map_smul' := by
    intro c J
    apply value_injective
    rfl
  norm_map' := norm_translate Y

theorem continuous_translate {n a : ℕ} (J : compatibleJets n a) :
    Continuous (fun Y : Coord n => translate Y J) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  exact PeriodicSpace.continuous_translate (J.val i)

end VelocityDetection.PeriodicSpace.Jets
end

noncomputable section
namespace VelocityDetection.PeriodicSpace.Jets
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open scoped Topology ContDiff ZeroAtInfty BigOperators

def evaluate {n a : ℕ} (X : Coord n) : compatibleJets n a →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun J => value J X
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
    1 (by
      intro J
      have hb := BoundedContinuousFunction.norm_coe_le_norm
        (realLift (entry J 0 (Nat.zero_le a) Fin.elim0)) X
      change ‖value J X‖ ≤ 1 * ‖J.val‖
      rw [one_mul]
      convert hb.trans (by simpa [entry] using (norm_le_pi_norm J.val ⟨⟨0, Nat.zero_lt_succ a⟩, Fin.elim0⟩)) using 1; all_goals first | rfl | simp [value])

@[simp] theorem evaluate_apply {n a : ℕ} (X : Coord n) (J : compatibleJets n a) :
    evaluate X J = value J X := rfl

theorem integrable_average {n a : ℕ} {k : Coord n → ℝ} (hk : Integrable k)
    (s : ℝ) (J : compatibleJets n a) :
    Integrable (fun Y => k Y • translate (s • Y) J) := by
  let : SecondCountableTopologyEither (Coord n) (compatibleJets n a) :=
    secondCountableTopologyEither_of_left _ _
  have hs : Continuous (fun Y : Coord n => s • Y) := continuous_id.const_smul s
  have ht : Continuous (fun Y : Coord n => translate (s • Y) J) :=
    (continuous_translate J).comp hs
  have hm : AEStronglyMeasurable (fun Y : Coord n => translate (s • Y) J) volume :=
    ht.aestronglyMeasurable
  apply (hk.norm.mul_const ‖J‖).mono'
  · exact hk.aestronglyMeasurable.smul hm
  · filter_upwards [] with Y
    simp only [norm_smul, norm_translate, le_refl]

def average {n a : ℕ} (k : Coord n → ℝ) (s : ℝ) (J : compatibleJets n a) :
    compatibleJets n a := ∫ Y, k Y • translate (s • Y) J

theorem norm_average_le {n a : ℕ} {k : Coord n → ℝ} (_hk : Integrable k)
    (s : ℝ) (J : compatibleJets n a) :
    ‖average k s J‖ ≤ (∫ Y, ‖k Y‖) * ‖J‖ := by
  calc
    ‖average k s J‖ ≤ ∫ Y, ‖k Y • translate (s • Y) J‖ := norm_integral_le_integral_norm _
    _ = (∫ Y, ‖k Y‖) * ‖J‖ := by
      simp only [norm_smul, norm_translate]
      exact integral_mul_const ‖J‖ (fun Y => ‖k Y‖)

def averageL {n a : ℕ} {k : Coord n → ℝ} (hk : Integrable k) (s : ℝ) :
    compatibleJets n a →L[ℝ] compatibleJets n a :=
  LinearMap.mkContinuous
    { toFun := average k s
      map_add' := by
        intro J K
        simp only [average, show ∀ Y, translate (s • Y) (J + K) =
          translate (s • Y) J + translate (s • Y) K from fun Y => (translateLI (s • Y)).map_add J K,
          smul_add]
        exact integral_add (integrable_average hk s J) (integrable_average hk s K)
      map_smul' := by
        intro c J
        simp only [average, show ∀ Y, translate (s • Y) (c • J) =
          c • translate (s • Y) J from fun Y => (translateLI (s • Y)).map_smul c J,
          smul_comm (k _) c]
        exact integral_smul c _ }
    (∫ Y, ‖k Y‖) (norm_average_le hk s)

@[simp] theorem averageL_apply {n a : ℕ} {k : Coord n → ℝ} (hk : Integrable k)
    (s : ℝ) (J : compatibleJets n a) : averageL hk s J = average k s J := rfl

@[simp] theorem average_zero_scale {n a : ℕ} (k : Coord n → ℝ)
    (J : compatibleJets n a) : average k 0 J = (∫ Y, k Y) • J := by
  simp only [average, zero_smul, translate_zero, integral_smul_const]

end VelocityDetection.PeriodicSpace.Jets
end

noncomputable section
namespace VelocityDetection.PeriodicSpace
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open scoped Topology ContDiff ZeroAtInfty BigOperators

def mul {n : ℕ} (v w : compatible n) : compatible n := v * w

@[simp] theorem mul_apply {n : ℕ} (v w : compatible n) (X : Coord n) :
    realLift (mul v w) X = realLift v X * realLift w X := rfl

theorem norm_mul_le {n : ℕ} (v w : compatible n) : ‖mul v w‖ ≤ ‖v‖ * ‖w‖ :=
  _root_.norm_mul_le v w

end VelocityDetection.PeriodicSpace
end

noncomputable section
namespace VelocityDetection.PeriodicSpace.Jets
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open scoped Topology ContDiff ZeroAtInfty BigOperators

def restrict {n a b : ℕ} (hab : a ≤ b) (J : compatibleJets n b) : compatibleJets n a :=
  ⟨fun ⟨k, w⟩ => entry J k.val (by omega) w, by
    intro k w X
    exact J.property ⟨k.val, by omega⟩ w X⟩

@[simp] theorem restrict_entry {n a b : ℕ} (hab : a ≤ b) (J : compatibleJets n b)
    (k : ℕ) (hk : k ≤ a) (w : Fin k → Fin n) :
    entry (restrict hab J) k hk w = entry J k (hk.trans hab) w := rfl

@[simp] theorem restrict_value {n a b : ℕ} (hab : a ≤ b) (J : compatibleJets n b) :
    value (restrict hab J) = value J := rfl

theorem norm_restrict_le {n a b : ℕ} (hab : a ≤ b) (J : compatibleJets n b) :
    ‖restrict hab J‖ ≤ ‖J‖ := by
  change ‖(restrict hab J).val‖ ≤ ‖J.val‖
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg J.val)).mpr
  intro ⟨k,w⟩
  exact norm_le_pi_norm J.val _

def restrictL {n a b : ℕ} (hab : a ≤ b) : compatibleJets n b →L[ℝ] compatibleJets n a :=
  LinearMap.mkContinuous
    { toFun := restrict hab
      map_add' := by intros; apply value_injective; rfl
      map_smul' := by intros; apply value_injective; rfl }
    1 (fun J => by change ‖restrict hab J‖ ≤ 1 * ‖J‖; rw [one_mul]; exact norm_restrict_le hab J)

end VelocityDetection.PeriodicSpace.Jets
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_PeriodicJetsCalculus
attribute [-simp] _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply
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

theorem init_cons {α : Type*} {k : ℕ} (i : α) (w : Fin (k + 1) → α) :
    Fin.init (Fin.cons (α := fun _ => α) i w) = Fin.cons (α := fun _ => α) i (Fin.init w) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [Fin.init]
  · simp [Fin.init]

theorem snoc_cons {α : Type*} {k : ℕ} (i j : α) (w : Fin k → α) :
    Fin.snoc (α := fun _ => α) (Fin.cons (α := fun _ => α) i w) j =
      Fin.cons (α := fun _ => α) i (Fin.snoc (α := fun _ => α) w j) := by
  funext l
  refine Fin.lastCases ?_ (fun l => ?_) l
  · simp
  · refine Fin.cases ?_ (fun l => ?_) l
    · simp
    · rw [Fin.snoc_castSucc, Fin.cons_succ, ← Fin.succ_castSucc,
        Fin.cons_succ, Fin.snoc_castSucc]

def differentiate {n a : ℕ} (i : Fin n) (J : compatibleJets n (a + 1)) : compatibleJets n a :=
  ⟨fun ⟨k,w⟩ => entry J (k.val + 1) (by omega) (Fin.snoc w i), by
    intro k w X
    have hh := J.property ⟨k.val + 1, by omega⟩ (Fin.snoc w i) X
    convert hh using 1
    · rfl
    · unfold gradient
      apply Finset.sum_congr rfl
      intro j _
      simp only [entry, snoc_cons]
      rfl⟩

@[simp] theorem differentiate_entry {n a : ℕ} (i : Fin n) (J : compatibleJets n (a + 1))
    (k : ℕ) (hk : k ≤ a) (w : Fin k → Fin n) :
    entry (differentiate i J) k hk w = entry J (k + 1) (by omega) (Fin.snoc w i) := rfl

theorem norm_differentiate_le {n a : ℕ} (i : Fin n) (J : compatibleJets n (a + 1)) :
    ‖differentiate i J‖ ≤ ‖J‖ := by
  change ‖(differentiate i J).val‖ ≤ ‖J.val‖
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg J.val)).mpr
  intro ⟨k,w⟩
  exact norm_le_pi_norm J.val _

def differentiateL {n a : ℕ} (i : Fin n) :
    compatibleJets n (a + 1) →L[ℝ] compatibleJets n a :=
  LinearMap.mkContinuous
    { toFun := differentiate i
      map_add' := by intros; apply Subtype.ext; rfl
      map_smul' := by intros; apply Subtype.ext; rfl }
    1 (fun J => by change ‖differentiate i J‖ ≤ 1 * ‖J‖; rw [one_mul]; exact norm_differentiate_le i J)

def glueData {n a : ℕ} (v : compatible n) (D : Fin n → compatibleJets n a) : Data n (a + 1) :=
  fun ⟨⟨k, hk⟩, w⟩ => match k, hk, w with
    | 0, _, _ => v
    | k + 1, hk, w => entry (D (w (Fin.last k))) k (by omega) (Fin.init w)

def firstGradient {n a : ℕ} (D : Fin n → compatibleJets n a) (X : Coord n) : Coord n →L[ℝ] ℝ :=
  ∑ i : Fin n, value (D i) X • ContinuousLinearMap.proj i

def glue {n a : ℕ} (v : compatible n) (D : Fin n → compatibleJets n a)
    (hd : ∀ X, HasFDerivAt (fun Y => realLift v Y) (firstGradient D X) X) :
    compatibleJets n (a + 1) :=
  ⟨glueData v D, by
    intro ⟨k,hk⟩ w X
    cases k with
    | zero =>
      have hw : w = Fin.elim0 := by ext j; exact Fin.elim0 j
      subst w
      convert hd X using 1
      · rfl
      · unfold gradient firstGradient
        apply Finset.sum_congr rfl
        intro i _
        change realLift (entry (D i) 0 (Nat.zero_le a)
          (Fin.init (Fin.cons (α := fun _ => Fin n) i Fin.elim0))) X •
            ContinuousLinearMap.proj i = _
        have he : Fin.init (Fin.cons (α := fun _ => Fin n) i Fin.elim0) = Fin.elim0 := by
          ext j; exact Fin.elim0 j
        rw [he]
        rfl
    | succ k =>
      have hh := entry_hasFDerivAt (D (w (Fin.last k))) k (by omega) (Fin.init w) X
      convert hh using 1
      · rfl
      · unfold gradient
        apply Finset.sum_congr rfl
        intro i _
        simp [glueData, entry, init_cons]⟩

@[simp] theorem glue_value {n a : ℕ} (v : compatible n) (D : Fin n → compatibleJets n a)
    (hd : ∀ X, HasFDerivAt (fun Y => realLift v Y) (firstGradient D X) X) :
    value (glue v D hd) = (fun X => realLift v X) := rfl

theorem norm_glue_le {n a : ℕ} (v : compatible n) (D : Fin n → compatibleJets n a)
    (hd : ∀ X, HasFDerivAt (fun Y => realLift v Y) (firstGradient D X) X)
    {B : ℝ} (hB : 0 ≤ B) (hv : ‖v‖ ≤ B) (hD : ∀ i, ‖D i‖ ≤ B) :
    ‖glue v D hd‖ ≤ B := by
  change ‖(glue v D hd).val‖ ≤ B
  apply (pi_norm_le_iff_of_nonneg hB).mpr
  intro ⟨⟨k,hk⟩,w⟩
  cases k with
  | zero => exact hv
  | succ k => exact (norm_le_pi_norm (D (w (Fin.last k))).val _).trans (hD _)

end VelocityDetection.PeriodicSpace.Jets
end

noncomputable section
namespace VelocityDetection.PeriodicSpace.Jets
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open scoped Topology ContDiff ZeroAtInfty BigOperators

@[simp] theorem value_add {n a : ℕ} (J K : compatibleJets n a) :
    value (J + K) = value J + value K := rfl

@[simp] theorem value_smul {n a : ℕ} (c : ℝ) (J : compatibleJets n a) :
    value (c • J) = c • value J := rfl

def ofValue {n : ℕ} (v : compatible n) : compatibleJets n 0 :=
  ⟨fun _ => v, by intro k; exact Fin.elim0 k⟩

@[simp] theorem value_ofValue {n : ℕ} (v : compatible n) :
    value (ofValue v) = (fun X => realLift v X) := rfl

theorem norm_ofValue_le {n : ℕ} (v : compatible n) : ‖ofValue v‖ ≤ ‖v‖ := by
  change ‖(ofValue v).val‖ ≤ ‖v‖
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr
  intro i
  exact le_rfl

theorem norm_entry_le {n a : ℕ} (J : compatibleJets n a) (k : ℕ) (hk : k ≤ a)
    (w : Fin k → Fin n) : ‖entry J k hk w‖ ≤ ‖J‖ := norm_le_pi_norm J.val _

theorem hasFDerivAt_value {n a : ℕ} (J : compatibleJets n (a + 1)) (X : Coord n) :
    HasFDerivAt (value J) (firstGradient (fun i => differentiate i J) X) X := by
  have hh := entry_hasFDerivAt J 0 (by omega) Fin.elim0 X
  refine hh.congr_fderiv (Eq.symm ?_)
  · unfold firstGradient gradient
    apply Finset.sum_congr rfl
    intro i _
    have he : Fin.snoc (α := fun _ => Fin n) Fin.elim0 i =
        Fin.cons (α := fun _ => Fin n) i Fin.elim0 := by
      funext j
      fin_cases j
      rfl
    change realLift (entry J 1 (by omega) (Fin.snoc Fin.elim0 i)) X •
      ContinuousLinearMap.proj i = realLift (entry J 1 (by omega) (Fin.cons i Fin.elim0)) X •
      ContinuousLinearMap.proj i
    rw [he]

theorem exists_product {n : ℕ} (a : ℕ) (J K : compatibleJets n a) :
    ∃ L : compatibleJets n a, value L = value J * value K ∧
      ‖L‖ ≤ (2 : ℝ)^a * ‖J‖ * ‖K‖ := by
  induction a with
  | zero =>
    let v := PeriodicSpace.mul (entry J 0 (by omega) Fin.elim0) (entry K 0 (by omega) Fin.elim0)
    refine ⟨ofValue v, rfl, ?_⟩
    calc
      ‖ofValue v‖ ≤ ‖v‖ := norm_ofValue_le v
      _ ≤ ‖entry J 0 (by omega) Fin.elim0‖ * ‖entry K 0 (by omega) Fin.elim0‖ :=
        PeriodicSpace.norm_mul_le _ _
      _ ≤ ‖J‖ * ‖K‖ := mul_le_mul (norm_entry_le J 0 (by omega) Fin.elim0)
        (norm_entry_le K 0 (by omega) Fin.elim0)
          (norm_nonneg (entry K 0 (by omega) Fin.elim0)) (norm_nonneg J)
      _ = _ := by simp only [pow_zero, one_mul]
  | succ a ih =>
    let Jr := restrict (Nat.le_succ a) J
    let Kr := restrict (Nat.le_succ a) K
    choose L hL hLn using (fun i : Fin n => ih (differentiate i J) Kr)
    choose M hM hMn using (fun i : Fin n => ih Jr (differentiate i K))
    let D := fun i : Fin n => L i + M i
    let v := PeriodicSpace.mul (entry J 0 (by omega) Fin.elim0) (entry K 0 (by omega) Fin.elim0)
    have hd (X : Coord n) : HasFDerivAt (fun Y => realLift v Y) (firstGradient D X) X := by
      have hp := (hasFDerivAt_value J X).mul (hasFDerivAt_value K X)
      convert hp using 1 <;> first | (with_reducible_and_instances rfl) | (try rfl)
      unfold firstGradient
      simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      change value (L i + M i) X • ContinuousLinearMap.proj i = _
      rw [value_add, Pi.add_apply, hL i, hM i]
      simp only [Pi.mul_apply, Jr, Kr, restrict_value, smul_smul, ← add_smul]
      congr 1
      ring
    have hnn : 0 ≤ (2 : ℝ)^a := by positivity
    have hJL (i : Fin n) : ‖L i‖ ≤ (2 : ℝ)^a * ‖J‖ * ‖K‖ := by
      apply (hLn i).trans
      exact mul_le_mul (mul_le_mul_of_nonneg_left (norm_differentiate_le i J) hnn)
        (norm_restrict_le (Nat.le_succ a) K) (norm_nonneg Kr)
        (mul_nonneg hnn (norm_nonneg J))
    have hKM (i : Fin n) : ‖M i‖ ≤ (2 : ℝ)^a * ‖J‖ * ‖K‖ := by
      apply (hMn i).trans
      exact mul_le_mul (mul_le_mul_of_nonneg_left (norm_restrict_le (Nat.le_succ a) J) hnn)
        (norm_differentiate_le i K) (norm_nonneg (differentiate i K))
        (mul_nonneg hnn (norm_nonneg J))
    refine ⟨glue v D hd, rfl, norm_glue_le v D hd (by positivity) ?_ ?_⟩
    · calc
        ‖v‖ ≤ ‖entry J 0 (by omega) Fin.elim0‖ * ‖entry K 0 (by omega) Fin.elim0‖ :=
          PeriodicSpace.norm_mul_le _ _
        _ ≤ ‖J‖ * ‖K‖ := mul_le_mul (norm_entry_le J 0 (by omega) Fin.elim0)
          (norm_entry_le K 0 (by omega) Fin.elim0)
          (norm_nonneg (entry K 0 (by omega) Fin.elim0)) (norm_nonneg J)
        _ ≤ (2 : ℝ)^(a + 1) * ‖J‖ * ‖K‖ := by
          have hp : (1 : ℝ) ≤ 2^(a + 1) := one_le_pow₀ (by norm_num)
          nlinarith [mul_nonneg (norm_nonneg J) (norm_nonneg K)]
    · intro i
      calc
        ‖D i‖ ≤ ‖L i‖ + ‖M i‖ := norm_add_le _ _
        _ ≤ (2 : ℝ)^a * ‖J‖ * ‖K‖ + (2 : ℝ)^a * ‖J‖ * ‖K‖ := add_le_add (hJL i) (hKM i)
        _ = _ := by rw [pow_succ]; ring

def product {n a : ℕ} (J K : compatibleJets n a) : compatibleJets n a :=
  (exists_product a J K).choose

@[simp] theorem value_product {n a : ℕ} (J K : compatibleJets n a) :
    value (product J K) = value J * value K := (exists_product a J K).choose_spec.1

theorem norm_product_le {n a : ℕ} (J K : compatibleJets n a) :
    ‖product J K‖ ≤ (2 : ℝ)^a * ‖J‖ * ‖K‖ := (exists_product a J K).choose_spec.2

def productLinear (n a : ℕ) : compatibleJets n a →ₗ[ℝ]
    compatibleJets n a →ₗ[ℝ] compatibleJets n a :=
  { toFun := fun J =>
      { toFun := product J
        map_add' := by
          intro K L; apply value_injective
          simp only [value_product, value_add, mul_add]
        map_smul' := by
          intro c K; apply value_injective
          ext X
          simp [value_product, mul_left_comm] }
    map_add' := by
      intro J K
      apply LinearMap.ext
      intro L
      apply value_injective
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
        value_product, value_add, add_mul]
    map_smul' := by
      intro c J
      apply LinearMap.ext
      intro K
      apply value_injective
      ext X
      simp [value_product, mul_assoc] }

def productL (n a : ℕ) : compatibleJets n a →L[ℝ]
    compatibleJets n a →L[ℝ] compatibleJets n a :=
  (productLinear n a).mkContinuous₂ (2^a) (norm_product_le (n := n) (a := a))

@[simp] theorem productL_apply {n a : ℕ} (J K : compatibleJets n a) :
    productL n a J K = product J K := rfl

end VelocityDetection.PeriodicSpace.Jets
end

noncomputable section
namespace VelocityDetection.PeriodicSpace.Jets
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open scoped Topology ContDiff ZeroAtInfty BigOperators
open HeatKernels

def heat {a : ℕ} (ν t : ℝ) : compatibleJets 2 a →L[ℝ] compatibleJets 2 a :=
  averageL (integrable_normal 2) (-Real.sqrt (2 * ν * t))

@[simp] theorem heat_zero {a : ℕ} (ν : ℝ) (J : compatibleJets 2 a) : heat ν 0 J = J := by
  simp [heat, averageL_apply, average_zero_scale]

end VelocityDetection.PeriodicSpace.Jets
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_PeriodicHeat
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

def heatGradient {a : ℕ} (ν t : ℝ) (i : Fin 2) :
    compatibleJets 2 a →L[ℝ] compatibleJets 2 a :=
  -(Real.sqrt (2 * ν * t))⁻¹ •
    averageL (a := a) (integrable_momentKernel i) (-Real.sqrt (2 * ν * t))

end VelocityDetection.PeriodicSpace.Jets
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_PeriodicSpaceRestrictLApply
attribute [-simp] _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply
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

@[simp] theorem restrictL_apply {n a b : ℕ} (hab : a ≤ b) (J : compatibleJets n b) :
    restrictL hab J = restrict hab J := rfl

@[simp] theorem restrict_product {n a b : ℕ} (hab : a ≤ b) (J K : compatibleJets n b) :
    restrict hab (product J K) = product (restrict hab J) (restrict hab K) := by
  apply value_injective
  simp only [restrict_value, value_product]

end VelocityDetection.PeriodicSpace.Jets
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_TailSpaceContDiffPartialDInfty
attribute [-instance] _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets
attribute [-simp] _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero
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

theorem contDiff_partialD_infty {n : ℕ} {f : Coord n → ℝ}
    (hf : ContDiff ℝ ∞ f) (i : Fin n) : ContDiff ℝ ∞ (partialD i f) := by
  have he : partialD i f = JointCalculus.dAlong (Pi.single i 1) f :=
    funext (partialD_eq_fderiv i (hf.differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)))
  rw [he]
  exact JointCalculus.contDiff_dAlong _ hf

theorem contDiff_wordPartial {n k : ℕ} {f : Coord n → ℝ}
    (hf : ContDiff ℝ ∞ f) (w : Fin k → Fin n) : ContDiff ℝ ∞ (wordPartial w f) := by
  induction k with
  | zero => exact hf
  | succ k ih => exact contDiff_partialD_infty (ih (Fin.tail w)) (w 0)

theorem compactSupport_wordPartial {n k : ℕ} {f : Coord n → ℝ}
    (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) (w : Fin k → Fin n) :
    HasCompactSupport (wordPartial w f) := by
  induction k with
  | zero => exact hs
  | succ k ih =>
    exact compactSupport_partialD (w 0)
      ((contDiff_wordPartial hf (Fin.tail w)).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) (ih (Fin.tail w))

def ofSmoothCompact {n : ℕ} (a : ℕ) (f : Coord n → ℝ)
    (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) : compatibleJets n a :=
  ⟨fun ⟨_,w⟩ => ofCompact (wordPartial w f)
      (contDiff_wordPartial hf w).continuous (compactSupport_wordPartial hf hs w), by
    intro k w X
    have hd := (contDiff_wordPartial hf w).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
    change HasFDerivAt (wordPartial w f)
      (∑ i : Fin n, wordPartial (Fin.cons i w) f X • ContinuousLinearMap.proj i) X
    have he : (∑ i : Fin n, wordPartial (Fin.cons i w) f X •
        (ContinuousLinearMap.proj i : Coord n →L[ℝ] ℝ)) = fderiv ℝ (wordPartial w f) X := by
      ext v
      simp only [sum_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.proj_apply,
        wordPartial_cons, fderiv_apply_eq_sum hd]
      exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
    rw [he]
    exact (hd X).hasFDerivAt⟩

@[simp] theorem value_ofSmoothCompact {n : ℕ} (a : ℕ) (f : Coord n → ℝ)
    (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    value (ofSmoothCompact a f hf hs) = f := rfl

@[simp] theorem entry_ofSmoothCompact {n : ℕ} (a : ℕ) (f : Coord n → ℝ)
    (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) (k : ℕ) (hk : k ≤ a)
    (w : Fin k → Fin n) :
    entry (ofSmoothCompact a f hf hs) k hk w = ofCompact (wordPartial w f)
      (contDiff_wordPartial hf w).continuous (compactSupport_wordPartial hf hs w) := rfl

theorem contDiff_uncurry_spatialD {n : ℕ} {f : ScalarField n}
    (hf : ContDiff ℝ ∞ (uncurry f)) (i : Fin n) :
    ContDiff ℝ ∞ (uncurry (spatialD i f)) := by
  have he : uncurry (spatialD i f) = JointCalculus.dAlong (0, Pi.single i 1) (uncurry f) :=
    funext (fun p => JointCalculus.spatialD_eq hf i p.1 p.2)
  rw [he]
  exact JointCalculus.contDiff_dAlong _ hf

theorem contDiff_uncurry_wordPartial {n k : ℕ} {f : ScalarField n}
    (hf : ContDiff ℝ ∞ (uncurry f)) (w : Fin k → Fin n) :
    ContDiff ℝ ∞ (fun p : ℝ × Coord n => wordPartial w (f p.1) p.2) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    exact contDiff_uncurry_spatialD (f := fun t => wordPartial (Fin.tail w) (f t))
      (ih (Fin.tail w)) (w 0)

theorem localSupport_wordPartial {k : ℕ} {f : ScalarField 2}
    (hf : ContDiff ℝ ∞ (uncurry f)) (hs : LocalHorizontalSupport f) (w : Fin k → Fin 2) :
    LocalHorizontalSupport (fun t => wordPartial w (f t)) := by
  induction k with
  | zero => exact hs
  | succ k ih => exact (ih (Fin.tail w)).spatialD (contDiff_uncurry_wordPartial hf (Fin.tail w)) (w 0)

def ofSupportedCurve (a : ℕ) {f : ScalarField 2}
    (hf : ContDiff ℝ ∞ (uncurry f)) (hs : LocalHorizontalSupport f) (t : ℝ) :
    compatibleJets 2 a := ofSmoothCompact a (f t)
      (hf.comp (contDiff_const.prodMk contDiff_id)) (hs.slice t)

@[simp] theorem value_ofSupportedCurve (a : ℕ) {f : ScalarField 2}
    (hf : ContDiff ℝ ∞ (uncurry f)) (hs : LocalHorizontalSupport f) (t : ℝ) :
    value (ofSupportedCurve a hf hs t) = f t := rfl

theorem continuous_ofSupportedCurve (a : ℕ) {f : ScalarField 2}
    (hf : ContDiff ℝ ∞ (uncurry f)) (hs : LocalHorizontalSupport f) :
    Continuous (ofSupportedCurve a hf hs) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro ⟨k,w⟩
  exact continuous_ofCompact_curve (f := fun t => wordPartial w (f t))
    (contDiff_uncurry_wordPartial hf w).continuous
    (localSupport_wordPartial hf hs w)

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

@[simp] theorem restrictL_apply {n a b : ℕ} (hab : a ≤ b) (J : compatibleJets n b) :
    restrictL hab J = restrict hab J := rfl

@[simp] theorem restrict_product {n a b : ℕ} (hab : a ≤ b) (J K : compatibleJets n b) :
    restrict hab (product J K) = product (restrict hab J) (restrict hab K) := by
  apply value_injective
  simp only [restrict_value, value_product]

end VelocityDetection.TailSpace.Jets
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
open HeatKernels SpatialCalculus

@[simp] theorem restrict_restrict {n a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (J : compatibleJets n c) : restrict hab (restrict hbc J) = restrict (hab.trans hbc) J := by
  apply value_injective
  rfl

def normalAverageDerivative {a : ℕ} (J : compatibleJets 2 (a + 1))
    (r : ℝ) (Y : Coord 2) : compatibleJets 2 a :=
  ∑ i : Fin 2, momentKernel i Y • translate (r • Y) (differentiate i J)

def laplaceJet {n a : ℕ} (J : compatibleJets n (a + 2)) : compatibleJets n a :=
  ∑ i : Fin n, differentiate i (differentiate i J)

def laplaceL (n a : ℕ) : compatibleJets n (a + 2) →L[ℝ] compatibleJets n a :=
  ∑ i : Fin n, (differentiateL i).comp (differentiateL i)

@[simp] theorem laplaceL_apply {n a : ℕ} (J : compatibleJets n (a + 2)) :
    laplaceL n a J = laplaceJet J := by simp [laplaceL, laplaceJet, differentiateL]

end VelocityDetection.PeriodicSpace.Jets
end

noncomputable section
namespace VelocityDetection.PeriodicSpace.Jets
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open scoped Topology ContDiff ZeroAtInfty BigOperators

def heatExtension {a : ℕ} (ν s : ℝ) (J : compatibleJets 2 (a + 2)) : compatibleJets 2 a :=
  heat ν s (restrict (by omega : a ≤ a + 2) J) + min s 0 • (ν • laplaceJet J)

@[simp] theorem heatExtension_of_nonneg {a : ℕ} (ν : ℝ) {s : ℝ} (hs : 0 ≤ s)
    (J : compatibleJets 2 (a + 2)) :
    heatExtension ν s J = heat ν s (restrict (by omega : a ≤ a + 2) J) := by
  simp only [heatExtension, min_eq_right hs, zero_smul, add_zero]

end VelocityDetection.PeriodicSpace.Jets
end

noncomputable section
namespace VelocityDetection.PeriodicSpace.Jets
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open scoped Topology ContDiff ZeroAtInfty BigOperators

@[simp] theorem differentiateL_apply {n a : ℕ} (i : Fin n)
    (J : compatibleJets n (a+1)) : differentiateL i J = differentiate i J := rfl

@[simp] theorem differentiate_translate {n a : ℕ} (i : Fin n) (Y : Coord n)
    (J : compatibleJets n (a+1)) :
    differentiate i (translate Y J) = translate Y (differentiate i J) := by
  apply Subtype.ext
  rfl

@[simp] theorem differentiate_average {n a : ℕ} (i : Fin n) {k : Coord n → ℝ}
    (hk : Integrable k) (s : ℝ) (J : compatibleJets n (a+1)) :
    differentiate i (average k s J) = average k s (differentiate i J) := by
  have hh := (differentiateL (n := n) (a := a) i).integral_comp_comm
    (integrable_average (a := a+1) hk s J)
  simpa only [map_smul, differentiateL_apply, differentiate_translate, average] using hh.symm

@[simp] theorem differentiate_heat {a : ℕ} (i : Fin 2) (ν t : ℝ)
    (J : compatibleJets 2 (a+1)) :
    differentiate i (heat ν t J) = heat ν t (differentiate i J) :=
  differentiate_average i (HeatKernels.integrable_normal 2) _ J

@[simp] theorem laplace_heat {a : ℕ} (ν t : ℝ) (J : compatibleJets 2 (a+2)) :
    laplaceJet (heat ν t J) = heat ν t (laplaceJet J) := by
  simp only [laplaceJet, differentiate_heat, map_sum]

end VelocityDetection.PeriodicSpace.Jets
end

noncomputable section
namespace VelocityDetection.PeriodicSpace
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators

@[simp] theorem cover_sub {n : ℕ} (X Y : Coord n) : cover (X-Y) = cover X - cover Y := rfl

theorem openQuotient_cover (n : ℕ) : IsOpenQuotientMap (@cover n) := by
  exact IsOpenQuotientMap.piMap (fun _ => QuotientAddGroup.isOpenQuotientMap_mk)

def ofPeriodic {n : ℕ} (f : Coord n → ℝ) (hf : Continuous f)
    (hp : FactorsThrough f cover) : compatible n :=
  (openQuotient_cover n).isQuotientMap.lift (f := ⟨cover, continuous_cover n⟩) ⟨f,hf⟩ hp

@[simp] theorem realLift_ofPeriodic {n : ℕ} (f : Coord n → ℝ) (hf : Continuous f)
    (hp : FactorsThrough f cover) (X : Coord n) :
    realLift (ofPeriodic f hf hp) X = f X := by
  exact congrArg (fun q : C(Coord n,ℝ) => q X)
    ((openQuotient_cover n).isQuotientMap.lift_comp (f := ⟨cover, continuous_cover n⟩) ⟨f,hf⟩ hp)

theorem periodic_partialD {n : ℕ} {f : Coord n → ℝ}
    (hf : Differentiable ℝ f) (hp : FactorsThrough f cover) (i : Fin n) :
    FactorsThrough (SpatialCalculus.partialD i f) cover := by
  intro X Y hXY
  have hzero : cover (Y-X) = 0 := by rw [cover_sub, hXY, sub_self]
  have he : (fun Z => f (Z + (Y-X))) = f := by
    funext Z
    apply hp
    rw [cover_add, hzero, add_zero]
  have hd := fderiv_comp_add_right (𝕜 := ℝ) (f := f) (x := X) (Y-X)
  rw [he] at hd
  have heXY : X + (Y-X) = Y := by abel
  rw [heXY] at hd
  rw [SpatialCalculus.partialD_eq_fderiv i hf X,
    SpatialCalculus.partialD_eq_fderiv i hf Y, hd]

end VelocityDetection.PeriodicSpace
end

noncomputable section
namespace VelocityDetection.PeriodicSpace.Jets
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators
open SpatialCalculus

theorem wordPartial_tailWordPartial {n k : ℕ} (w : Fin k → Fin n) (f : Coord n → ℝ) :
    wordPartial w f = TailSpace.Jets.wordPartial w f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change partialD (w 0) (wordPartial (Fin.tail w) f) =
      partialD (w 0) (TailSpace.Jets.wordPartial (Fin.tail w) f)
    rw [ih]

theorem contDiff_wordPartial {n k : ℕ} {f : Coord n → ℝ}
    (hf : ContDiff ℝ ∞ f) (w : Fin k → Fin n) : ContDiff ℝ ∞ (wordPartial w f) := by
  rw [wordPartial_tailWordPartial]
  exact TailSpace.Jets.contDiff_wordPartial hf w

theorem contDiff_uncurry_wordPartial {n k : ℕ} {f : ScalarField n}
    (hf : ContDiff ℝ ∞ (uncurry f)) (w : Fin k → Fin n) :
    ContDiff ℝ ∞ (fun p : ℝ × Coord n => wordPartial w (f p.1) p.2) := by
  simp only [wordPartial_tailWordPartial]
  exact TailSpace.Jets.contDiff_uncurry_wordPartial hf w

theorem periodic_wordPartial {n k : ℕ} {f : Coord n → ℝ}
    (hf : ContDiff ℝ ∞ f) (hp : FactorsThrough f cover) (w : Fin k → Fin n) :
    FactorsThrough (wordPartial w f) cover := by
  induction k with
  | zero => exact hp
  | succ k ih =>
    exact periodic_partialD
      ((contDiff_wordPartial hf (Fin.tail w)).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) (ih (Fin.tail w)) (w 0)

def ofSmoothPeriodic {n : ℕ} (a : ℕ) (f : Coord n → ℝ)
    (hf : ContDiff ℝ ∞ f) (hp : FactorsThrough f cover) : compatibleJets n a :=
  ⟨fun ⟨_,w⟩ => ofPeriodic (wordPartial w f)
      (contDiff_wordPartial hf w).continuous (periodic_wordPartial hf hp w), by
    intro k w X
    have hd := (contDiff_wordPartial hf w).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
    simp only [gradient, realLift_ofPeriodic]
    have he : (∑ i : Fin n, wordPartial (Fin.cons i w) f X •
        (ContinuousLinearMap.proj i : Coord n →L[ℝ] ℝ)) = fderiv ℝ (wordPartial w f) X := by
      ext v
      simp only [sum_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.proj_apply,
        wordPartial_cons, fderiv_apply_eq_sum hd]
      exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
    rw [he]
    exact (hd X).hasFDerivAt⟩

@[simp] theorem value_ofSmoothPeriodic {n : ℕ} (a : ℕ) (f : Coord n → ℝ)
    (hf : ContDiff ℝ ∞ f) (hp : FactorsThrough f cover) :
    value (ofSmoothPeriodic a f hf hp) = f := by
  funext X
  exact realLift_ofPeriodic f hf.continuous hp X

end VelocityDetection.PeriodicSpace.Jets
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_Periodization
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

def lattice (k : Fin n → ℤ) : Coord n := fun i => (k i : ℝ)

@[simp] theorem lattice_zero : lattice (0 : Fin n → ℤ) = 0 := by ext; simp [lattice]

@[simp] theorem lattice_add (k l : Fin n → ℤ) : lattice (k+l) = lattice k + lattice l := by
  ext; simp [lattice]

def extend (f : ℝ → Coord n → E) (t : ℝ) (X : Coord n) : E :=
  ∑' k : Fin n → ℤ, f t (X-lattice k)

def box (N : ℕ) : Finset (Fin n → ℤ) :=
  Finset.Icc (fun _ => -(N:ℤ)) (fun _ => (N:ℤ))

theorem extend_finite {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → Coord n → E} {C : ℝ}
    (hf : ∀ t X, f t X ≠ 0 → ∀ i, |X i| ≤ C) {N : ℕ} {X : Coord n}
    (hX : ‖X‖ + C < N) (t : ℝ) :
    extend f t X = ∑ k ∈ box (n := n) N, f t (X-lattice k) := by
  classical
  apply tsum_eq_sum
  intro k hk
  by_contra hn
  have hle : ∀ i, -(N:ℤ) ≤ k i ∧ k i ≤ (N:ℤ) := by
    intro i
    have hh := hf t (X-lattice k) hn i
    have hi : |X i| ≤ ‖X‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm X i
    change |X i - (k i:ℝ)| ≤ C at hh
    have hb : -(N:ℝ) < (k i:ℝ) ∧ (k i:ℝ) < N := by
      obtain ⟨ha,hb⟩ := abs_le.mp hh
      obtain ⟨hc,hd⟩ := abs_le.mp hi
      constructor <;> linarith
    exact ⟨by exact_mod_cast hb.1.le, by exact_mod_cast hb.2.le⟩
  exact hk (Finset.mem_Icc.mpr ⟨fun i => (hle i).1, fun i => (hle i).2⟩)

theorem contDiff_extend {f : ℝ → Coord n → E} {C : ℝ} {r : ℕ∞}
    (hf : ContDiff ℝ r (uncurry f))
    (hs : ∀ t X, f t X ≠ 0 → ∀ i, |X i| ≤ C) :
    ContDiff ℝ r (uncurry (extend f)) := by
  classical
  apply contDiff_iff_contDiffAt.mpr
  intro p
  obtain ⟨N,hN⟩ := exists_nat_gt (‖p.2‖ + C)
  have hh : ContDiff ℝ r (fun q : ℝ × Coord n =>
      ∑ k ∈ box (n := n) N, f q.1 (q.2-lattice k)) := by
    apply ContDiff.sum
    intro k _
    exact hf.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const))
  apply hh.contDiffAt.congr_of_eventuallyEq
  have hv : ∀ᶠ q : ℝ × Coord n in 𝓝 p, ‖q.2‖+C < N :=
    (isOpen_lt (continuous_snd.norm.add_const C) continuous_const).mem_nhds hN
  exact hv.mono (fun q hq => extend_finite hs hq q.1)

theorem extend_add_lattice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → Coord n → E) (t : ℝ) (X : Coord n)
    (k : Fin n → ℤ) : extend f t (X+lattice k) = extend f t X := by
  unfold extend
  have hh := (Equiv.addRight k).tsum_eq (fun l => f t (X+lattice k-lattice l))
  convert hh.symm using 1
  all_goals try with_reducible_and_instances rfl
  apply tsum_congr
  intro l
  congr 1
  change X - lattice l = X + lattice k - lattice (l+k)
  rw [lattice_add]
  abel

theorem cover_eq_iff {X Y : Coord n} :
    cover X = cover Y ↔ ∃ k : Fin n → ℤ, X = Y+lattice k := by
  constructor
  · intro h
    have hh (i : Fin n) : ∃ k : ℤ, (k:ℝ) = X i-Y i := by
      have hi : ((X i-Y i : ℝ) : AddCircle (1:ℝ)) = 0 := by
        change cover (X-Y) i = 0
        rw [cover_sub,h,sub_self]
        rfl
      simpa using ((AddCircle.coe_eq_zero_iff (1:ℝ)).mp hi)
    choose k hk using hh
    refine ⟨k,?_⟩
    ext i
    change X i = Y i+(k i:ℝ)
    rw [hk]
    ring
  · rintro ⟨k,rfl⟩
    rw [cover_add]
    have hz : cover (lattice k) = 0 := by
      ext i
      apply (AddCircle.coe_eq_zero_iff (1:ℝ)).mpr
      exact ⟨k i,by simp [lattice]⟩
    rw [hz,add_zero]

theorem periodic_extend (f : ℝ → Coord n → E) (t : ℝ) :
    FactorsThrough (extend f t) cover := by
  intro X Y h
  obtain ⟨k,rfl⟩ := cover_eq_iff.mp h
  exact extend_add_lattice f t Y k

end VelocityDetection.Periodization
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_ChartRouting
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

def scale (N : ℕ) : ℝ := (1024 * (count A.K A.D (N+1) + 4))⁻¹

theorem scale_pos (N : ℕ) : 0 < scale A N := by
  have hd : 0 ≤ count A.K A.D (N+1) := by
    unfold count
    exact mul_nonneg A.K_nonneg (pow_nonneg (by linarith [A.D_ge_one]) _)
  unfold scale
  positivity

theorem scale_small (N : ℕ) : scale A N ≤ (1/4096 : ℝ) := by
  have hd : 0 ≤ count A.K A.D (N+1) := by
    unfold count
    exact mul_nonneg A.K_nonneg (pow_nonneg (by linarith [A.D_ge_one]) _)
  change (1024 * (count A.K A.D (N+1) + 4))⁻¹ ≤ _
  have hp : 0 < 1024 * (count A.K A.D (N+1) + 4) := by positivity
  rw [inv_eq_one_div]
  apply (div_le_iff₀ hp).mpr
  nlinarith

theorem scaled_address (N k : ℕ) (hk : (k:ℝ) ≤ count A.K A.D (N+1)) :
    scale A N * ((k:ℝ)+2) ≤ (1/1024 : ℝ) := by
  have hh : scale A N * (count A.K A.D (N+1)+4) = (1/1024:ℝ) := by
    unfold scale
    have hp : 0 < count A.K A.D (N+1)+4 := by
      have hd : 0 ≤ count A.K A.D (N+1) := by
        unfold count
        exact mul_nonneg A.K_nonneg (pow_nonneg (by linarith [A.D_ge_one]) _)
      linarith
    field_simp
  rw [← hh]
  exact mul_le_mul_of_nonneg_left (by linarith) (scale_pos A N).le

def origin : Coord 2 := ![1/4,1/2]

def targetHeight (N n : ℕ) (c : A.Instruction n) : ℝ :=
  if A.sign n c = 1 then -(7/16:ℝ) else -scale A N

def path (N n : ℕ) (c : A.Instruction n) (s : ℝ) : Coord 2 :=
  origin + center (n:ℝ) 1 (scale A N) (scale A N)
    (targetHeight A N n c / scale A N) (A.source n c) (A.target n c) s

@[fun_prop] theorem contDiff_path (N n : ℕ) (c : A.Instruction n) :
    ContDiff ℝ ∞ (path A N n c) := by unfold path; fun_prop

theorem theta_order (a T s : ℝ) : theta a T 2 s ≤ theta a T 0 s := by
  unfold theta ramp
  exact Real.smoothTransition.monotone (by norm_num only [Nat.cast_ofNat, Nat.cast_zero] <;> linarith)

theorem center_in_rectangle {S σ lo hi xmax : ℝ} {k l : ℕ}
    (hS0 : 0 ≤ S) (hk : S * k ≤ xmax) (hl : S * l ≤ xmax)
    (hrow : privateRow S k ∈ Icc lo hi) (hsource : -S ∈ Icc lo hi)
    (htarget : σ*S ∈ Icc lo hi) (a T s : ℝ) :
    (center a T S S σ k l s 0 ∈ Icc (0:ℝ) xmax) ∧
    (center a T S S σ k l s 1 ∈ Icc lo hi) := by
  have ht (j : ℕ) : theta a T j s ∈ Icc (0:ℝ) 1 :=
    ⟨ramp_nonneg _, ramp_le_one _⟩
  have hm := theta_order a T s
  constructor
  · change 0 ≤ (1-theta a T 1 s)*S*k+theta a T 1 s*S*l ∧
      (1-theta a T 1 s)*S*k+theta a T 1 s*S*l ≤ xmax
    have hp : 0 ≤ 1 - theta a T 1 s := by linarith [(ht 1).2]
    constructor
    · exact add_nonneg (mul_nonneg (mul_nonneg hp hS0) (Nat.cast_nonneg _))
        (mul_nonneg (mul_nonneg (ht 1).1 hS0) (Nat.cast_nonneg _))
    · have h₁ := mul_le_mul_of_nonneg_left hk hp
      have h₂ := mul_le_mul_of_nonneg_left hl (ht 1).1
      nlinarith
  · change lo ≤ -(1-theta a T 0 s)*S+
        (theta a T 0 s-theta a T 2 s)*privateRow S k+theta a T 2 s*σ*S ∧
      -(1-theta a T 0 s)*S+
        (theta a T 0 s-theta a T 2 s)*privateRow S k+theta a T 2 s*σ*S ≤ hi
    have hp : 0 ≤ 1-theta a T 0 s := by linarith [(ht 0).2]
    have hq : 0 ≤ theta a T 0 s-theta a T 2 s := sub_nonneg.mpr hm
    have h₁ := mul_le_mul_of_nonneg_left hsource.1 hp
    have h₂ := mul_le_mul_of_nonneg_left hrow.1 hq
    have h₃ := mul_le_mul_of_nonneg_left htarget.1 (ht 2).1
    have h₄ := mul_le_mul_of_nonneg_left hsource.2 hp
    have h₅ := mul_le_mul_of_nonneg_left hrow.2 hq
    have h₆ := mul_le_mul_of_nonneg_left htarget.2 (ht 2).1
    constructor <;> nlinarith

theorem path_bounds (N n : ℕ) (c : A.Instruction n) (hn : n < N) (s : ℝ) :
    path A N n c s 0 ∈ Icc (1/4:ℝ) (1/4+1/1024) ∧
    path A N n c s 1 ∈ Icc (1/16:ℝ) (1/2) := by
  have hk := scaled_address A N (A.source n c)
    ((A.source_count n c).trans (count_mono A.K_nonneg A.D_ge_one (by omega)))
  have hl := scaled_address A N (A.target n c)
    ((A.target_count n c).trans (count_mono A.K_nonneg A.D_ge_one (by omega)))
  have hS := scale_pos A N
  have hsmall := scale_small A N
  have hheight : targetHeight A N n c ∈ Icc (-(7/16):ℝ) 0 := by
    unfold targetHeight
    split_ifs <;> constructor <;> linarith
  have hh := center_in_rectangle hS.le
    (show scale A N * (A.source n c:ℝ) ≤ (1/1024:ℝ) by nlinarith)
    (show scale A N * (A.target n c:ℝ) ≤ (1/1024:ℝ) by nlinarith)
    (show privateRow (scale A N) (A.source n c) ∈ Icc (-(7/16):ℝ) 0 by
      dsimp [privateRow]; constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) (A.source n c)])
    (show -scale A N ∈ Icc (-(7/16):ℝ) 0 by constructor <;> linarith)
    (show targetHeight A N n c / scale A N * scale A N ∈ Icc (-(7/16):ℝ) 0 by
      rwa [div_mul_cancel₀ _ (ne_of_gt hS)]) (n:ℝ) 1 s
  change 1/4+center _ _ _ _ _ _ _ s 0 ∈ Icc _ _ ∧
    1/2+center _ _ _ _ _ _ _ s 1 ∈ Icc _ _
  exact ⟨⟨by linarith [hh.1.1],by linarith [hh.1.2]⟩,
    ⟨by linarith [hh.2.1],by linarith [hh.2.2]⟩⟩

def radius (N : ℕ) : ℝ := scale A N / 16

theorem radius_pos (N : ℕ) : 0 < radius A N := div_pos (scale_pos A N) (by norm_num)

def stage (N n : ℕ) : VectorField 2 := fun s X =>
  ∑ c : A.Instruction n, TranslationGates.field (radius A N)
    (path A N n c s) (deriv (path A N n c) s) X

@[fun_prop] theorem contDiff_stage (N n : ℕ) : ContDiff ℝ ∞ (uncurry (stage A N n)) := by
  unfold stage
  apply ContDiff.sum
  intro c _
  exact TranslationGates.contDiff_movingField _ (contDiff_path A N n c)
    ((contDiff_infty_iff_deriv.mp (contDiff_path A N n c)).2)

end VelocityDetection.ChartRouting
end

noncomputable section
namespace VelocityDetection.ChartRouting
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators
open Expanding CenterPaths SpatialCalculus Periodization
variable (A : RoutingData)

def chartSet : Set (Coord 2) := Icc ![1/8,1/32] ![3/8,3/4]

theorem chartSet_interior {X : Coord 2} (hX : X ∈ chartSet) :
    ∀ i, X i ∈ Ioo (0:ℝ) 1 := by
  intro i
  fin_cases i
  · have h₁ := hX.1 (0 : Fin 2)
    have h₂ := hX.2 (0 : Fin 2)
    norm_num only [Matrix.cons_val_zero] at h₁ h₂
    change 0 < X 0 ∧ X 0 < 1
    constructor <;> linarith
  · have h₁ := hX.1 (1 : Fin 2)
    have h₂ := hX.2 (1 : Fin 2)
    norm_num only [Matrix.cons_val_one, Matrix.cons_val_zero] at h₁ h₂
    change 0 < X 1 ∧ X 1 < 1
    constructor <;> linarith

theorem path_neighborhood (N n : ℕ) (c : A.Instruction n) (hn : n < N)
    (s : ℝ) (X : Coord 2) (hX : ∀ i, |X i-path A N n c s i| ≤ 3*radius A N) :
    X ∈ chartSet := by
  have hb := path_bounds A N n c hn s
  have hR : 3*radius A N ≤ (3/65536:ℝ) := by
    unfold radius
    linarith [scale_small A N]
  have hx := abs_le.mp (hX 0)
  have hy := abs_le.mp (hX 1)
  constructor <;> intro i <;> fin_cases i
  · change (1/8:ℝ) ≤ X 0
    linarith [hb.1.1]
  · change (1/32:ℝ) ≤ X 1
    linarith [hb.2.1]
  · change X 0 ≤ (3/8:ℝ)
    linarith [hb.1.2]
  · change X 1 ≤ (3/4:ℝ)
    linarith [hb.2.2]

theorem stage_support (N n : ℕ) (hn : n < N) (s : ℝ) (X : Coord 2)
    (hX : stage A N n s X ≠ 0) : X ∈ chartSet := by
  unfold stage at hX
  obtain ⟨c,_,hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hX
  apply path_neighborhood A N n c hn s X
  intro i
  apply le_of_lt
  by_contra hi
  exact hc (TranslationGates.field_zero_outside (radius_pos A N) _ _ _ ⟨i,not_lt.mp hi⟩)

def finiteField (N : ℕ) : VectorField 2 := fun s X => ∑ n ∈ Finset.range N, stage A N n s X

@[fun_prop] theorem contDiff_prefix (N : ℕ) : ContDiff ℝ ∞ (uncurry (finiteField A N)) := by
  unfold finiteField
  exact ContDiff.sum (fun n _ => contDiff_stage A N n)

theorem prefix_support (N : ℕ) (s : ℝ) (X : Coord 2) (hX : finiteField A N s X ≠ 0) :
    X ∈ chartSet := by
  unfold finiteField at hX
  obtain ⟨n,hn,h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hX
  exact stage_support A N n (Finset.mem_range.mp hn) s X h

def periodicPrefix (N : ℕ) : VectorField 2 := Periodization.extend (finiteField A N)

@[fun_prop] theorem contDiff_periodicPrefix (N : ℕ) :
    ContDiff ℝ ∞ (uncurry (periodicPrefix A N)) := by
  apply contDiff_extend (C := 1) (contDiff_prefix A N)
  intro s X hX i
  have hi := chartSet_interior (prefix_support A N s X hX) i
  rw [abs_of_pos hi.1]
  exact hi.2.le

theorem periodic_periodicPrefix (N : ℕ) (s : ℝ) :
    FactorsThrough (periodicPrefix A N s) PeriodicSpace.cover := periodic_extend _ _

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

def joinAt (c : ℝ) (f g : ℝ → ℝ) : ℝ → ℝ :=
  fun x => if x ≤ c then f x else g x

def polynomial (s : ℝ) : ℝ := 10 * s ^ 3 - 15 * s ^ 4 + 6 * s ^ 5

def step : ℝ → ℝ := joinAt 0 (fun _ => 0) (joinAt 1 polynomial (fun _ => 1))

end VelocityDetection.Cutoff
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_SmoothBump
attribute [-instance] _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets _root_.OAI.VelocityDetection.TailSpace.instCompleteSpaceSubtypeProdZeroAtInftyContinuousMapCoordRealAEEqFunVolumeMemAddSubgroupLpOfNatENNRealSubmoduleCompatible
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

@[fun_prop] theorem contDiff_profile : ContDiff ℝ ∞ profile := by unfold profile; fun_prop

theorem profile_zero {s : ℝ} (hs : 1 ≤ |s|) : profile s = 0 := by
  apply window_zero_outside
  simp only [Nat.cast_ofNat]
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3)]
  linarith

theorem compactSupport_profile : HasCompactSupport profile := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc : IsCompact (Icc (-1:ℝ) 1))
  intro s hs
  have h := lt_of_not_ge (fun h => hs (profile_zero h))
  exact ⟨(abs_lt.mp h).1.le,(abs_lt.mp h).2.le⟩

theorem exists_second_bound : ∃ B : ℕ, 0 < B ∧ ∀ s : ℝ, |deriv (deriv profile) s| ≤ B := by
  obtain ⟨C,hC,h⟩ := UniformDerivatives.compact (I := Unit) contDiff_profile compactSupport_profile 2
  obtain ⟨B,hB⟩ := exists_nat_gt (max C 0)
  refine ⟨B,by exact_mod_cast (lt_of_le_of_lt (le_max_right C 0) hB),fun s => ?_⟩
  have hb := h () s
  simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_succ,iteratedDeriv_zero,
    Real.norm_eq_abs] at hb
  exact hb.trans ((le_max_left C 0).trans hB.le)

def bound : ℕ := exists_second_bound.choose

theorem bound_pos : 0 < bound := exists_second_bound.choose_spec.1

def packet (R : ℝ) (X : Coord 2) : ℝ := profile (X 0/R)*profile (X 1/R)

@[fun_prop] theorem contDiff_packet (R : ℝ) : ContDiff ℝ ∞ (packet R) := by
  unfold packet
  fun_prop

theorem packet_zero {R : ℝ} (hR : 0 < R) {X : Coord 2}
    (hX : ∃ i, R ≤ |X i|) : packet R X = 0 := by
  obtain ⟨i,hi⟩ := hX
  have hh : 1 ≤ |X i/R| := by rw [abs_div,abs_of_pos hR,le_div_iff₀ hR,one_mul]; exact hi
  fin_cases i
  · change 1 ≤ |X 0/R| at hh
    simp only [packet,profile_zero hh,zero_mul]
  · change 1 ≤ |X 1/R| at hh
    simp only [packet,profile_zero hh,mul_zero]

end VelocityDetection.SmoothBump
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_BurstSchedule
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

def amplitude (r : ℝ) : ℝ := step (8*r)-step (8*r-7)

def phase (N : ℕ) (r : ℝ) : ℝ := N*(step (8*r-1)-step (8*r-5))

@[fun_prop] theorem contDiff_amplitude : ContDiff ℝ ∞ amplitude := by
  unfold amplitude
  exact (Real.smoothTransition.contDiff.comp (by fun_prop)).sub
    (Real.smoothTransition.contDiff.comp (by fun_prop))

@[fun_prop] theorem contDiff_phase (N : ℕ) : ContDiff ℝ ∞ (phase N) := by
  unfold phase
  exact contDiff_const.mul ((Real.smoothTransition.contDiff.comp (by fun_prop)).sub
    (Real.smoothTransition.contDiff.comp (by fun_prop)))

theorem deriv_amplitude (r : ℝ) : deriv amplitude r = 8*(pulse (8*r)-pulse (8*r-7)) := by
  have h₀ := (differentiable_step (8*r)).hasDerivAt.comp r ((hasDerivAt_id r).const_mul 8)
  have h₁ := (differentiable_step (8*r-7)).hasDerivAt.comp r
    (((hasDerivAt_id r).const_mul 8).sub_const 7)
  convert! (h₀.sub h₁).deriv using 1
  all_goals try with_reducible_and_instances rfl
  simp only [pulse]
  ring

theorem deriv_phase (N : ℕ) (r : ℝ) : deriv (phase N) r =
    N*8*(pulse (8*r-1)-pulse (8*r-5)) := by
  have h₀ := (differentiable_step (8*r-1)).hasDerivAt.comp r
    (((hasDerivAt_id r).const_mul 8).sub_const 1)
  have h₁ := (differentiable_step (8*r-5)).hasDerivAt.comp r
    (((hasDerivAt_id r).const_mul 8).sub_const 5)
  convert! ((h₀.sub h₁).const_mul (N:ℝ)).deriv using 1
  all_goals try with_reducible_and_instances rfl
  simp only [pulse]
  ring

theorem deriv_amplitude_before {r : ℝ} (hr : r ≤ 0) : deriv amplitude r = 0 := by
  rw [deriv_amplitude,pulse_zero_of_nonpos (by linarith : 8*r ≤ 0),
    pulse_zero_of_nonpos (by linarith : 8*r-7 ≤ 0),sub_self,mul_zero]

theorem deriv_amplitude_after {r : ℝ} (hr : 1 ≤ r) : deriv amplitude r = 0 := by
  rw [deriv_amplitude,pulse_zero_of_one_le (by linarith : 1 ≤ 8*r),
    pulse_zero_of_one_le (by linarith : 1 ≤ 8*r-7),sub_self,mul_zero]

theorem deriv_phase_before (N : ℕ) {r : ℝ} (hr : r ≤ 1/8) : deriv (phase N) r = 0 := by
  rw [deriv_phase,pulse_zero_of_nonpos (by linarith : 8*r-1 ≤ 0),
    pulse_zero_of_nonpos (by linarith : 8*r-5 ≤ 0),sub_self,mul_zero]

theorem deriv_phase_after (N : ℕ) {r : ℝ} (hr : 3/4 ≤ r) : deriv (phase N) r = 0 := by
  rw [deriv_phase,pulse_zero_of_one_le (by linarith : 1 ≤ 8*r-1),
    pulse_zero_of_one_le (by linarith : 1 ≤ 8*r-5),sub_self,mul_zero]

def error (k : ℕ) : ℝ := (1/16)*(1/2)^k

theorem error_pos (k : ℕ) : 0 < error k := by unfold error; positivity

theorem error_small (k : ℕ) : error k ≤ 1/16 := by
  unfold error
  exact mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))

end VelocityDetection.BurstSchedule
end

noncomputable section
namespace VelocityDetection.BurstSchedule
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators
open SmoothProfiles
variable (A : RoutingData) (ν : ℝ)

def lapBound (k : ℕ) : ℝ := 2*(SmoothBump.bound:ℝ)/(ChartRouting.radius A (k+1))^2

def duration (k : ℕ) : ℝ := error k/(3*(1+ν*lapBound A k))

theorem lapBound_pos (k : ℕ) : 0 < lapBound A k := by
  unfold lapBound
  exact div_pos (mul_pos (by norm_num) (by exact_mod_cast SmoothBump.bound_pos))
    (sq_pos_of_pos (ChartRouting.radius_pos A (k+1)))

theorem duration_pos (hν : 0 ≤ ν) (k : ℕ) : 0 < duration A ν k := by
  unfold duration
  exact div_pos (error_pos k) (by nlinarith [lapBound_pos A k])

theorem duration_small (hν : 0 ≤ ν) (k : ℕ) : duration A ν k ≤ 1/48 := by
  have hh : 0 ≤ ν*lapBound A k := mul_nonneg hν (lapBound_pos A k).le
  unfold duration
  apply (div_le_iff₀ (by linarith : 0 < 3*(1+ν*lapBound A k))).mpr
  linarith [error_small k]

def localTime (k : ℕ) (t : ℝ) : ℝ := (t-(k+1))/duration A ν k

def weight (k : ℕ) (t : ℝ) : ℝ := amplitude (localTime A ν k t)

def clock (k : ℕ) (t : ℝ) : ℝ := phase (k+1) (localTime A ν k t)

@[fun_prop] theorem contDiff_localTime (k : ℕ) : ContDiff ℝ ∞ (localTime A ν k) := by
  unfold localTime
  fun_prop

@[fun_prop] theorem contDiff_weight (k : ℕ) : ContDiff ℝ ∞ (weight A ν k) :=
  contDiff_amplitude.comp (contDiff_localTime A ν k)

@[fun_prop] theorem contDiff_clock (k : ℕ) : ContDiff ℝ ∞ (clock A ν k) :=
  (contDiff_phase (k+1)).comp (contDiff_localTime A ν k)

theorem deriv_weight (k : ℕ) (t : ℝ) : deriv (weight A ν k) t =
    deriv amplitude (localTime A ν k t)/duration A ν k := by
  have ht := ((hasDerivAt_id t).sub_const ((k:ℝ)+1)).div_const (duration A ν k)
  have hh := (contDiff_amplitude.differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) (localTime A ν k t)).hasDerivAt.comp t ht
  convert! hh.deriv using 1
  all_goals try with_reducible_and_instances rfl
  ring

theorem deriv_clock (k : ℕ) (t : ℝ) : deriv (clock A ν k) t =
    deriv (phase (k+1)) (localTime A ν k t)/duration A ν k := by
  have ht := ((hasDerivAt_id t).sub_const ((k:ℝ)+1)).div_const (duration A ν k)
  have hh := ((contDiff_phase (k+1)).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) (localTime A ν k t)).hasDerivAt.comp t ht
  convert! hh.deriv using 1
  all_goals try with_reducible_and_instances rfl
  ring

def barrier (k : ℕ) (t : ℝ) : ℝ := error k*Cutoff.step ((localTime A ν k t+1)/3)

end VelocityDetection.BurstSchedule
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_CenterPathsSignedCenter
attribute [-instance] _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets _root_.OAI.VelocityDetection.TailSpace.instCompleteSpaceSubtypeProdZeroAtInftyContinuousMapCoordRealAEEqFunVolumeMemAddSubgroupLpOfNatENNRealSubmoduleCompatible
attribute [-simp] _root_.OAI.VelocityDetection.Cylinder.join_split _root_.OAI.VelocityDetection.HeatKernels.integral_kernel _root_.OAI.VelocityDetection.HeatKernels.integral_normal _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.TailSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.entry_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.TailSpace.Jets.glue_value _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_add _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.TailSpace.Jets.heat_zero _root_.OAI.VelocityDetection.TailSpace.Jets.norm_translate _root_.OAI.VelocityDetection.TailSpace.Jets.productL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrictL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_entry _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_product _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_add _root_.OAI.VelocityDetection.TailSpace.Jets.translate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.translate_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_zero _root_.OAI.VelocityDetection.TailSpace.Jets.value_add _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSupportedCurve _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.TailSpace.Jets.value_product _root_.OAI.VelocityDetection.TailSpace.Jets.value_smul _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.TailSpace.eval_apply _root_.OAI.VelocityDetection.TailSpace.mul_apply _root_.OAI.VelocityDetection.TailSpace.norm_translate _root_.OAI.VelocityDetection.TailSpace.ofCompact_apply _root_.OAI.VelocityDetection.TailSpace.toC0_apply _root_.OAI.VelocityDetection.TailSpace.toL1_apply _root_.OAI.VelocityDetection.TailSpace.translate_add _root_.OAI.VelocityDetection.TailSpace.translate_apply _root_.OAI.VelocityDetection.TailSpace.translate_zero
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

def signedCenter (a T S S' σ₀ σ₁ : ℝ) (k l : ℕ) (t : ℝ) : Coord 2 :=
  center a T S S' σ₁ k l t + ![0, (1 - theta a T 0 t) * (σ₀ + 1) * S]

@[fun_prop] theorem contDiff_signedCenter (a T S S' σ₀ σ₁ : ℝ) (k l : ℕ) :
    ContDiff ℝ ∞ (signedCenter a T S S' σ₀ σ₁ k l) := by
  unfold signedCenter
  apply ContDiff.add (contDiff_center _ _ _ _ _ _ _)
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> dsimp <;> fun_prop

end VelocityDetection.CenterPaths
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_Observation
attribute [-instance] _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets _root_.OAI.VelocityDetection.TailSpace.instCompleteSpaceSubtypeProdZeroAtInftyContinuousMapCoordRealAEEqFunVolumeMemAddSubgroupLpOfNatENNRealSubmoduleCompatible
attribute [-simp] _root_.OAI.VelocityDetection.Cylinder.join_split _root_.OAI.VelocityDetection.HeatKernels.integral_kernel _root_.OAI.VelocityDetection.HeatKernels.integral_normal _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.TailSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.entry_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.TailSpace.Jets.glue_value _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_add _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.TailSpace.Jets.heat_zero _root_.OAI.VelocityDetection.TailSpace.Jets.norm_translate _root_.OAI.VelocityDetection.TailSpace.Jets.productL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrictL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_entry _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_product _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_add _root_.OAI.VelocityDetection.TailSpace.Jets.translate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.translate_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_zero _root_.OAI.VelocityDetection.TailSpace.Jets.value_add _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSupportedCurve _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.TailSpace.Jets.value_product _root_.OAI.VelocityDetection.TailSpace.Jets.value_smul _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.TailSpace.eval_apply _root_.OAI.VelocityDetection.TailSpace.mul_apply _root_.OAI.VelocityDetection.TailSpace.norm_translate _root_.OAI.VelocityDetection.TailSpace.ofCompact_apply _root_.OAI.VelocityDetection.TailSpace.toC0_apply _root_.OAI.VelocityDetection.TailSpace.toL1_apply _root_.OAI.VelocityDetection.TailSpace.translate_add _root_.OAI.VelocityDetection.TailSpace.translate_apply _root_.OAI.VelocityDetection.TailSpace.translate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.Observation
open scoped BigOperators Topology ContDiff
open Set Function Filter
open MeasureTheory

@[simp] theorem horizontal_join (X : Coord 2) (z : ℝ) : horizontal (join X z) = X := by
  ext i
  fin_cases i <;> simp [horizontal, join]

end VelocityDetection.Observation
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_CylinderDLift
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

def horizontalD (i : Fin 3) (f : ScalarField 2) : ScalarField 2 :=
  fun t X => (![spatialD 0 f t X, spatialD 1 f t X, 0] : Fin 3 → ℝ) i

@[fun_prop] theorem contDiff_horizontalD {f : ScalarField 2}
    (hf : ContDiff ℝ ∞ (uncurry f)) (i : Fin 3) :
    ContDiff ℝ ∞ (uncurry (horizontalD i f)) := by
  fin_cases i
  · change ContDiff ℝ ∞ (uncurry (spatialD 0 f))
    have hh : uncurry (spatialD 0 f) = JointCalculus.dAlong (0, Pi.single 0 1) (uncurry f) :=
      funext fun q => JointCalculus.spatialD_eq hf 0 q.1 q.2
    rw [hh]
    exact JointCalculus.contDiff_dAlong (0, Pi.single 0 1) hf
  · change ContDiff ℝ ∞ (uncurry (spatialD 1 f))
    have hh : uncurry (spatialD 1 f) = JointCalculus.dAlong (0, Pi.single 1 1) (uncurry f) :=
      funext fun q => JointCalculus.spatialD_eq hf 1 q.1 q.2
    rw [hh]
    exact JointCalculus.contDiff_dAlong (0, Pi.single 1 1) hf
  · exact contDiff_const

end VelocityDetection.Cylinder
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_HeatKernelsIntegrableOnInvSqrt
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

theorem integrableOn_inv_sqrt {T : ℝ} (hT : 0 ≤ T) :
    IntegrableOn (fun s : ℝ => (Real.sqrt s)⁻¹) (Ioc (0 : ℝ) T) := by
  have hi : IntegrableOn (fun s : ℝ => s ^ (-(1 / 2) : ℝ)) (Ioc (0 : ℝ) T) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2)))
  apply hi.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [Real.rpow_neg hs.1.le, Real.sqrt_eq_rpow]

end VelocityDetection.HeatKernels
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
variable {E : Type*} [NormedAddCommGroup E]
variable {T : ℝ} (hT : 0 ≤ T)

abbrev Curve (T : ℝ) (E : Type*) [TopologicalSpace E] := C(Icc (0 : ℝ) T, E)

def extend (q : Curve T E) (r : ℝ) : E := q (projIcc 0 T hT r)

theorem continuous_extend [NormedSpace ℝ E] [CompleteSpace E]
    (q : Curve T E) : Continuous (extend hT q) :=
  q.continuous.comp continuous_projIcc

@[simp] theorem extend_of_mem [NormedSpace ℝ E] [CompleteSpace E]
    (q : Curve T E) {r : ℝ} (hr : r ∈ Icc 0 T) :
    extend hT q r = q ⟨r, hr⟩ := by rw [extend, projIcc_of_mem hT hr]

theorem norm_extend_le [NormedSpace ℝ E] [CompleteSpace E]
    (q : Curve T E) (r : ℝ) : ‖extend hT q r‖ ≤ ‖q‖ :=
  q.norm_coe_le_norm _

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
variable {T : ℝ} (hT : 0 ≤ T)
variable (K : ℝ → ℝ → E →L[ℝ] E) (β : ℝ → ℝ)

def raw (q : Curve T E) (t : ℝ) : E :=
  ∫ s in Ioc (0 : ℝ) T, (Iic t).indicator (fun s => K s (t - s) (extend hT q (t - s))) s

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
variable {T : ℝ} (hT : 0 ≤ T)
variable (K : ℝ → ℝ → E →L[ℝ] E) (β : ℝ → ℝ)
variable (hK : ContinuousOn (fun p : ℝ × ℝ × E => K p.1 p.2.1 p.2.2) (Ioi (0 : ℝ) ×ˢ univ))
variable (hβ : IntegrableOn β (Ioc (0 : ℝ) T))
variable (hβ0 : ∀ s ∈ Ioc (0 : ℝ) T, 0 ≤ β s)
variable (hbound : ∀ s ∈ Ioc (0 : ℝ) T, ∀ r : ℝ, ∀ v : E, ‖K s r v‖ ≤ β s * ‖v‖)

include hK hβ hβ0 hbound

theorem integrable_raw (q : Curve T E) (t : ℝ) :
    Integrable (fun s => (Iic t).indicator (fun s => K s (t - s) (extend hT q (t - s))) s)
      (volume.restrict (Ioc (0 : ℝ) T)) := by
  have hc : ContinuousOn (fun s => K s (t - s) (extend hT q (t - s))) (Ioc (0 : ℝ) T) := by
    apply hK.comp (continuous_id.prodMk ((continuous_const.sub continuous_id).prodMk
      ((continuous_extend hT q).comp (continuous_const.sub continuous_id)))).continuousOn
    intro s hs
    exact ⟨hs.1, mem_univ _⟩
  apply (hβ.mul_const ‖q‖).mono'
  · exact hc.aestronglyMeasurable measurableSet_Ioc |>.indicator measurableSet_Iic
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    by_cases hst : s ≤ t
    · rw [Set.indicator_of_mem (s := Iic t) hst]
      exact (hbound s hs _ _).trans (mul_le_mul_of_nonneg_left (norm_extend_le hT q _) (hβ0 s hs))
    · rw [Set.indicator_of_notMem (s := Iic t) hst]
      exact le_trans (by simp) (mul_nonneg (hβ0 s hs) (norm_nonneg q))

theorem continuous_raw (q : Curve T E) : Continuous (raw hT K q) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply continuousAt_of_dominated (bound := fun s => β s * ‖q‖)
  · exact Eventually.of_forall (fun r => (integrable_raw hT K β hK hβ hβ0 hbound q r).aestronglyMeasurable)
  · apply Eventually.of_forall
    intro r
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    by_cases hsr : s ≤ r
    · rw [Set.indicator_of_mem (s := Iic r) hsr]
      exact (hbound s hs _ _).trans (mul_le_mul_of_nonneg_left (norm_extend_le hT q _) (hβ0 s hs))
    · rw [Set.indicator_of_notMem (s := Iic r) hsr]
      exact le_trans (by simp) (mul_nonneg (hβ0 s hs) (norm_nonneg q))
  · exact hβ.mul_const ‖q‖
  · have hne : ∀ᵐ s : ℝ ∂volume.restrict (Ioc (0 : ℝ) T), s ≠ t := by
      rw [ae_iff]
      simp only [not_not, ofPred_eq_eq_singleton]
      simp
    filter_upwards [hne, ae_restrict_mem measurableSet_Ioc] with s hst hs
    have hc : Continuous (fun r => K s (r - s) (extend hT q (r - s))) := by
      rw [← continuousOn_univ]
      apply hK.comp (continuous_const.prodMk ((continuous_id.sub continuous_const).prodMk
        ((continuous_extend hT q).comp (continuous_id.sub continuous_const)))).continuousOn
      exact fun _ _ => ⟨hs.1, mem_univ _⟩
    rcases lt_or_gt_of_ne hst with hst | hts
    · have he : (fun r => (Iic r).indicator (fun s => K s (r - s) (extend hT q (r - s))) s) =ᶠ[𝓝 t]
          (fun r => K s (r - s) (extend hT q (r - s))) := by
        filter_upwards [lt_mem_nhds hst] with r hr
        exact Set.indicator_of_mem (s := Iic r) hr.le _
      exact hc.continuousAt.congr_of_eventuallyEq he
    · have he : (fun r => (Iic r).indicator (fun s => K s (r - s) (extend hT q (r - s))) s) =ᶠ[𝓝 t]
          (fun _ => (0 : E)) := by
        filter_upwards [gt_mem_nhds hts] with r hr
        exact Set.indicator_of_notMem (s := Iic r) (not_le.mpr hr) _
      exact continuousAt_const.congr_of_eventuallyEq he

theorem norm_raw_le (q : Curve T E) (t : ℝ) :
    ‖raw hT K q t‖ ≤ (∫ s in Ioc (0 : ℝ) T, β s) * ‖q‖ := by
  calc
    ‖raw hT K q t‖ ≤ ∫ s in Ioc (0 : ℝ) T,
        ‖(Iic t).indicator (fun s => K s (t - s) (extend hT q (t - s))) s‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ s in Ioc (0 : ℝ) T, β s * ‖q‖ := by
      apply integral_mono_ae (integrable_raw hT K β hK hβ hβ0 hbound q t).norm (hβ.mul_const ‖q‖)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      by_cases hst : s ≤ t
      · rw [Set.indicator_of_mem (s := Iic t) hst]
        exact (hbound s hs _ _).trans (mul_le_mul_of_nonneg_left (norm_extend_le hT q _) (hβ0 s hs))
      · rw [Set.indicator_of_notMem (s := Iic t) hst]
        exact le_trans (by simp) (mul_nonneg (hβ0 s hs) (norm_nonneg q))
    _ = _ := integral_mul_const _ _

def operator : Curve T E →L[ℝ] Curve T E :=
  LinearMap.mkContinuous
    { toFun := fun q => ⟨fun t => raw hT K q t.val,
        (continuous_raw hT K β hK hβ hβ0 hbound q).comp continuous_subtype_val⟩
      map_add' := by
        intro q r
        ext t
        change raw hT K (q + r) t.val = raw hT K q t.val + raw hT K r t.val
        simp only [raw, extend, ContinuousMap.add_apply, map_add, indicator_add]
        exact integral_add (integrable_raw hT K β hK hβ hβ0 hbound q t.val)
          (integrable_raw hT K β hK hβ hβ0 hbound r t.val)
      map_smul' := by
        intro c q
        ext t
        change raw hT K (c • q) t.val = c • raw hT K q t.val
        simp only [raw, extend, ContinuousMap.smul_apply, map_smul, indicator_smul]
        exact integral_smul c _ }
    (∫ s in Ioc (0 : ℝ) T, β s) (by
      intro q
      apply (ContinuousMap.norm_le _ (mul_nonneg (integral_nonneg_of_ae
        ((ae_restrict_mem measurableSet_Ioc).mono (fun s hs => hβ0 s hs))) (norm_nonneg q))).mpr
      intro t
      exact norm_raw_le hT K β hK hβ hβ0 hbound q t.val)

@[simp] theorem operator_apply (q : Curve T E) (t : Icc (0 : ℝ) T) :
    operator hT K β hK hβ hβ0 hbound q t = raw hT K q t.val := rfl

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

theorem raw_eq_integral [CompleteSpace E] (q : Curve T E) {t : ℝ} (ht : t ∈ Icc 0 T) :
    raw hT K q t = ∫ s in Ioc (0 : ℝ) t, K s (t - s) (extend hT q (t - s)) := by
  rw [raw, integral_indicator measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioc_of_le ht.2]

@[simp] theorem raw_zero [CompleteSpace E] (q : Curve T E) : raw hT K q 0 = 0 := by
  rw [raw_eq_integral hT K q ⟨le_rfl, hT⟩]
  simp

def weight (σ : ℝ) (q : Curve T E) : Curve T E :=
  ⟨fun t => Real.exp (σ * t.val) • q t,
    (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).smul q.continuous⟩

@[simp] theorem weight_apply [CompleteSpace E] (σ : ℝ) (q : Curve T E) (t : Icc (0 : ℝ) T) :
    weight σ q t = Real.exp (σ * t.val) • q t := rfl

@[simp] theorem weight_add [CompleteSpace E] (σ : ℝ) (q r : Curve T E) :
    weight σ (q + r) = weight σ q + weight σ r := by
  ext t
  simp [weight, smul_add]

@[simp] theorem weight_weight [CompleteSpace E] (σ κ : ℝ) (q : Curve T E) :
    weight σ (weight κ q) = weight (σ + κ) q := by
  ext t
  simp only [weight_apply, smul_smul, ← Real.exp_add]
  congr 2
  ring

@[simp] theorem weight_zero [CompleteSpace E] (q : Curve T E) : weight 0 q = q := by
  ext t
  simp

@[simp] theorem weight_neg_weight [CompleteSpace E] (σ : ℝ) (q : Curve T E) :
    weight (-σ) (weight σ q) = q := by rw [weight_weight, neg_add_cancel, weight_zero]

end VelocityDetection.WeakVolterra
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_MildScalar
attribute [-instance] _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets
attribute [-simp] _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.TailSpace.Jets.entry_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.restrictL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_product _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSupportedCurve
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

abbrev E (a : ℕ) := compatibleJets 2 a

abbrev TimeCurve (T : ℝ) (a : ℕ) := Curve T (E a)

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
open HeatKernels TailSpace.Jets WeakVolterra
variable {T : ℝ} {a : ℕ} (hT : 0 ≤ T) {ν : ℝ} (hν : 0 < ν)
variable (W : Fin 2 → TimeCurve T a)

def driftKernel (s r : ℝ) : E a →L[ℝ] E a :=
  -∑ i : Fin 2, (heatGradient ν s i).comp (productL 2 a (extend hT (W i) r))

@[simp] theorem driftKernel_apply (s r : ℝ) (J : E a) :
    driftKernel hT (ν := ν) W s r J =
      -∑ i : Fin 2, heatGradient ν s i (product (extend hT (W i) r) J) := by
  simp [driftKernel]

end VelocityDetection.MildScalar
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_MildScalarMild
attribute [-instance] _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets
attribute [-simp] _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero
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

end VelocityDetection.MildScalar
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_MildScalarSupportedData
attribute [-instance] _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets
attribute [-simp] _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero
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

structure SupportedData where
  scalar : ScalarField 2
  smooth : ContDiff ℝ ∞ (uncurry scalar)
  support : TailSpace.LocalHorizontalSupport scalar

end VelocityDetection.MildScalar
end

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

def jets (d : SupportedData) (a : ℕ) (t : ℝ) : E a :=
  ofSupportedCurve a d.smooth d.support t

@[simp] theorem jets_value (d : SupportedData) (a : ℕ) (t : ℝ) :
    value (d.jets a t) = d.scalar t := rfl

theorem continuous_jets (d : SupportedData) (a : ℕ) : Continuous (d.jets a) :=
  continuous_ofSupportedCurve a d.smooth d.support

def curve (d : SupportedData) (T : ℝ) (a : ℕ) : TimeCurve T a :=
  ⟨fun t => d.jets a t.val, (d.continuous_jets a).comp continuous_subtype_val⟩

@[simp] theorem curve_apply (d : SupportedData) (T : ℝ) (a : ℕ) (t : Icc (0 : ℝ) T) :
    d.curve T a t = d.jets a t.val := rfl

@[simp] theorem short_curve (d : SupportedData) {S T : ℝ} (hST : S ≤ T) (a : ℕ) :
    shortCurve hST (d.curve T a) = d.curve S a := rfl

end VelocityDetection.MildScalar.SupportedData
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_TailSpaceRestrictRestrict
attribute [-instance] _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets
attribute [-simp] _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero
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

@[simp] theorem restrict_restrict {n a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (J : compatibleJets n c) : restrict hab (restrict hbc J) = restrict (hab.trans hbc) J := by
  apply value_injective
  rfl

def normalAverageDerivative {a : ℕ} (J : compatibleJets 2 (a + 1))
    (r : ℝ) (Y : Coord 2) : compatibleJets 2 a :=
  ∑ i : Fin 2, momentKernel i Y • translate (r • Y) (differentiate i J)

def laplaceJet {n a : ℕ} (J : compatibleJets n (a + 2)) : compatibleJets n a :=
  ∑ i : Fin n, differentiate i (differentiate i J)

def laplaceL (n a : ℕ) : compatibleJets n (a + 2) →L[ℝ] compatibleJets n a :=
  ∑ i : Fin n, (differentiateL i).comp (differentiateL i)

@[simp] theorem laplaceL_apply {n a : ℕ} (J : compatibleJets n (a + 2)) :
    laplaceL n a J = laplaceJet J := by simp [laplaceL, laplaceJet, differentiateL]

end VelocityDetection.TailSpace.Jets
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_TailSpaceHeatExtension
attribute [-instance] _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets
attribute [-simp] _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero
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

def heatExtension {a : ℕ} (ν s : ℝ) (J : compatibleJets 2 (a + 2)) : compatibleJets 2 a :=
  heat ν s (restrict (by omega : a ≤ a + 2) J) + min s 0 • (ν • laplaceJet J)

@[simp] theorem heatExtension_of_nonneg {a : ℕ} (ν : ℝ) {s : ℝ} (hs : 0 ≤ s)
    (J : compatibleJets 2 (a + 2)) :
    heatExtension ν s J = heat ν s (restrict (by omega : a ≤ a + 2) J) := by
  simp only [heatExtension, min_eq_right hs, zero_smul, add_zero]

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

@[simp] theorem differentiateL_apply {n a : ℕ} (i : Fin n)
    (J : compatibleJets n (a+1)) : differentiateL i J = differentiate i J := rfl

@[simp] theorem differentiate_translate {n a : ℕ} (i : Fin n) (Y : Coord n)
    (J : compatibleJets n (a+1)) :
    differentiate i (translate Y J) = translate Y (differentiate i J) := by
  apply Subtype.ext
  rfl

@[simp] theorem differentiate_average {n a : ℕ} (i : Fin n) {k : Coord n → ℝ}
    (hk : Integrable k) (s : ℝ) (J : compatibleJets n (a+1)) :
    differentiate i (average k s J) = average k s (differentiate i J) := by
  have hh := (differentiateL (n := n) (a := a) i).integral_comp_comm
    (integrable_average (a := a+1) hk s J)
  simpa only [map_smul, differentiateL_apply, differentiate_translate, average] using hh.symm

@[simp] theorem differentiate_heat {a : ℕ} (i : Fin 2) (ν t : ℝ)
    (J : compatibleJets 2 (a+1)) :
    differentiate i (heat ν t J) = heat ν t (differentiate i J) :=
  differentiate_average i (HeatKernels.integrable_normal 2) _ J

@[simp] theorem laplace_heat {a : ℕ} (ν t : ℝ) (J : compatibleJets 2 (a+2)) :
    laplaceJet (heat ν t J) = heat ν t (laplaceJet J) := by
  simp only [laplaceJet, differentiate_heat, map_sum]

end VelocityDetection.TailSpace.Jets
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_MildScalarGlobalJetsClamp
attribute [-instance] _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets
attribute [-simp] _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero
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

def valueTailL (a : ℕ) : E a →L[ℝ] TailSpace.compatible 2 :=
  LinearMap.mkContinuous
    { toFun := fun J : E a => entry J 0 (Nat.zero_le a) Fin.elim0
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
    1 (fun J : E a => by
      change ‖entry J 0 (Nat.zero_le a) Fin.elim0‖ ≤ 1 * ‖J‖
      rw [one_mul]
      exact norm_entry_le J 0 (Nat.zero_le a) Fin.elim0)

@[simp] theorem valueTailL_apply (a : ℕ) (J : E a) :
    (valueTailL a J).val.1 = (entry J 0 (Nat.zero_le a) Fin.elim0).val.1 := rfl

end VelocityDetection.MildScalar
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_SmoothProfilesLocalSupportImpulse
attribute [-simp] _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_restrict
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.SmoothProfiles
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology

theorem localSupport_impulse (p : Coord 2) : TailSpace.LocalHorizontalSupport (impulse p) := by
  intro T hT
  refine ⟨Prod.snd '' tsupport (uncurry (impulse p)),
    (compactSupport_impulse p).image continuous_snd, ?_⟩
  intro t _ X hX
  change uncurry (impulse p) (t,X) = 0
  apply image_eq_zero_of_notMem_tsupport
  intro hp
  exact hX ⟨(t,X),hp,rfl⟩

def impulseData (p : Coord 2) : MildScalar.SupportedData :=
  ⟨impulse p, contDiff_impulse p, localSupport_impulse p⟩

@[simp] theorem impulseData_scalar (p : Coord 2) : (impulseData p).scalar = impulse p := rfl

end VelocityDetection.SmoothProfiles
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_RoutingSupport
attribute [-simp] _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero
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

theorem localSupport_field (hν : 0 < ν) (i : Fin 2) :
    LocalHorizontalSupport (fun t X => field A ν t X i) := by
  intro T hT
  obtain ⟨K, hK, hzero⟩ := finiteCylinderSupport A ν hν T
  refine ⟨K, hK, ?_⟩
  intro t ht X hX
  by_cases ht0 : 0 ≤ t
  · exact congrFun (hzero t ht0 ((le_abs_self t).trans ht) X hX) i
  · have h := field_at_rest A ν hν (show t ≤ 1 by linarith) X
    exact congrFun h i

def driftData (hν : 0 < ν) (i : Fin 2) : MildScalar.SupportedData :=
  ⟨fun t X => field A ν t X i,
    (contDiff_apply ℝ ℝ i).comp (contDiff_field A ν hν),
    localSupport_field A ν hν i⟩

@[simp] theorem driftData_scalar (hν : 0 < ν) (i : Fin 2) (t : ℝ) (X : Coord 2) :
    (driftData A ν hν i).scalar t X = field A ν t X i := rfl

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
open Expanding SmoothProfiles SpatialCalculus

structure Trace (A : RoutingData) where
  address : ℕ → ℕ
  stopped : ℕ → Bool
  instruction : ∀ n, stopped n = false → A.Instruction n
  source_eq : ∀ n h, A.source n (instruction n h) = address n
  target_eq : ∀ n h, A.target n (instruction n h) = address (n + 1)
  sign_eq : ∀ n h, A.sign n (instruction n h) = if stopped (n + 1) then 1 else -1

end VelocityDetection.RoutingArray
end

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
open Expanding SmoothProfiles SpatialCalculus
variable (A : RoutingData) (ν : ℝ) (tr : Trace A)

def Trace.sign {A : RoutingData} (tr : Trace A) (n : ℕ) : ℝ := if tr.stopped n then 1 else -1

def runPath (n : ℕ) : ℝ → Coord 2 :=
  CenterPaths.signedCenter (startTime ν A.K A.D n) (duration ν A.K A.D n)
    (spacing ν A.K A.D n) (spacing ν A.K A.D (n + 1))
    (tr.sign n) (tr.sign (n + 1)) (tr.address n) (tr.address (n + 1))

@[fun_prop] theorem contDiff_runPath (n : ℕ) : ContDiff ℝ ∞ (runPath A ν tr n) :=
  CenterPaths.contDiff_signedCenter _ _ _ _ _ _ _ _

end VelocityDetection.RoutingArray
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_ChartTrace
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

def height (n : ℕ) : ℝ := if tr.stopped n then -(7/16:ℝ) else -scale A N

def vertex (n : ℕ) : Coord 2 :=
  origin + ![scale A N * tr.address n, height A tr N n]

def segment (n : ℕ) (s : ℝ) : Coord 2 :=
  origin + signedCenter (n:ℝ) 1 (scale A N) (scale A N)
    (height A tr N n / scale A N) (height A tr N (n+1) / scale A N)
    (tr.address n) (tr.address (n+1)) s

@[fun_prop] theorem contDiff_segment (n : ℕ) : ContDiff ℝ ∞ (segment A tr N n) := by
  unfold segment
  fun_prop

def route (s : ℝ) : Coord 2 := vertex A tr N 0 +
  ∑ k ∈ Finset.range N, (segment A tr N k s - vertex A tr N k)

@[fun_prop] theorem contDiff_route : ContDiff ℝ ∞ (route A tr N) := by
  unfold route
  exact contDiff_const.add (ContDiff.sum (fun k _ => (contDiff_segment A tr N k).sub contDiff_const))

end VelocityDetection.ChartTrace
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_BurstBlock
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.BurstBlock
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators
open ChartRouting BurstSchedule Periodization SpatialCalculus
variable (A : RoutingData) (ν : ℝ)

def initial (N q : ℕ) : Coord 2 := origin + ![scale A N*q,-scale A N]

def rawField (k : ℕ) : VectorField 2 := fun t X =>
  deriv (clock A ν k) t • finiteField A (k+1) (clock A ν k t) X

def field (k : ℕ) : VectorField 2 := fun t X =>
  deriv (clock A ν k) t • periodicPrefix A (k+1) (clock A ν k t) X

def rawSource (q k : ℕ) : ScalarField 2 := fun t X =>
  deriv (weight A ν k) t * SmoothBump.packet (radius A (k+1)) (X-initial A (k+1) q)

def source (q k : ℕ) : ScalarField 2 := extend (rawSource A ν q k)

theorem contDiff_time_smul {n : ℕ} {a : ℝ → ℝ} {V : VectorField n}
    (ha : ContDiff ℝ ∞ a) (hV : ContDiff ℝ ∞ (uncurry V)) :
    ContDiff ℝ ∞ (uncurry (fun t X => deriv a t • V (a t) X)) := by
  have hd : ContDiff ℝ ∞ (fun p : ℝ × Coord n => deriv a p.1) :=
    (contDiff_infty_iff_deriv.mp ha).2.comp contDiff_fst
  have hv : ContDiff ℝ ∞ (fun p : ℝ × Coord n => V (a p.1) p.2) :=
    hV.comp ((ha.comp contDiff_fst).prodMk contDiff_snd)
  exact hd.fun_smul hv

@[fun_prop] theorem contDiff_rawField (k : ℕ) : ContDiff ℝ ∞ (uncurry (rawField A ν k)) :=
  contDiff_time_smul (contDiff_clock A ν k) (contDiff_prefix A (k+1))

@[fun_prop] theorem contDiff_field (k : ℕ) : ContDiff ℝ ∞ (uncurry (field A ν k)) :=
  contDiff_time_smul (contDiff_clock A ν k) (contDiff_periodicPrefix A (k+1))

@[fun_prop] theorem contDiff_rawSource (q k : ℕ) : ContDiff ℝ ∞ (uncurry (rawSource A ν q k)) := by
  exact ((contDiff_infty_iff_deriv.mp (contDiff_weight A ν k)).2.comp contDiff_fst).mul
    ((SmoothBump.contDiff_packet _).comp (contDiff_snd.sub contDiff_const))

theorem field_periodic (k : ℕ) (t : ℝ) :
    FactorsThrough (field A ν k t) PeriodicSpace.cover := by
  intro X Y hXY
  change deriv (clock A ν k) t • periodicPrefix A (k+1) (clock A ν k t) X = _
  rw [periodic_periodicPrefix A (k+1) (clock A ν k t) hXY]
  rfl

theorem bounded_rawSource (q k : ℕ) : ∃ C : ℝ,
    ∀ t X, rawSource A ν q k t X ≠ 0 → ∀ i, |X i| ≤ C := by
  refine ⟨radius A (k+1)+‖initial A (k+1) q‖,?_⟩
  intro t X h i
  have hpacket : SmoothBump.packet (radius A (k+1)) (X-initial A (k+1) q) ≠ 0 := right_ne_zero_of_mul h
  have hh : |X i-initial A (k+1) q i| < radius A (k+1) :=
    lt_of_not_ge (fun hi => hpacket (SmoothBump.packet_zero (radius_pos A (k+1)) ⟨i,hi⟩))
  have hi : |initial A (k+1) q i| ≤ ‖initial A (k+1) q‖ := by simpa using norm_le_pi_norm (initial A (k+1) q) i
  have ht := abs_add_le (X i-initial A (k+1) q i) (initial A (k+1) q i)
  simpa only [sub_add_cancel] using ht.trans (add_le_add hh.le hi)

@[fun_prop] theorem contDiff_source (q k : ℕ) : ContDiff ℝ ∞ (uncurry (source A ν q k)) := by
  obtain ⟨C,hC⟩ := bounded_rawSource A ν q k
  exact contDiff_extend (contDiff_rawSource A ν q k) hC

theorem field_zero (k : ℕ) {t : ℝ} (ht : localTime A ν k t ≤ 0 ∨ 1 ≤ localTime A ν k t) :
    field A ν k t = 0 := by
  have hd : deriv (clock A ν k) t = 0 := by
    rw [deriv_clock]
    rcases ht with h | h
    · rw [deriv_phase_before (k+1) (by linarith),zero_div]
    · rw [deriv_phase_after (k+1) (by linarith),zero_div]
  funext X
  change deriv (clock A ν k) t • periodicPrefix A (k+1) (clock A ν k t) X = 0
  rw [hd,zero_smul]

theorem source_zero (q k : ℕ) {t : ℝ} (ht : localTime A ν k t ≤ 0 ∨ 1 ≤ localTime A ν k t) :
    source A ν q k t = 0 := by
  have hd : deriv (weight A ν k) t = 0 := by
    rw [deriv_weight]
    rcases ht with h | h
    · rw [deriv_amplitude_before h,zero_div]
    · rw [deriv_amplitude_after h,zero_div]
  funext X
  change (∑' j : Fin 2 → ℤ, deriv (weight A ν k) t*SmoothBump.packet (radius A (k+1))
    (X-Periodization.lattice j-initial A (k+1) q)) = 0
  simp only [hd,zero_mul,tsum_zero]

end VelocityDetection.BurstBlock
end

noncomputable section
namespace VelocityDetection.BurstBlock
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators
open ChartRouting BurstSchedule Periodization SpatialCalculus
variable (A : RoutingData) (ν : ℝ)
variable (tr : RoutingArray.Trace A)

def center (k : ℕ) (t : ℝ) : Coord 2 := ChartTrace.route A tr (k+1) (clock A ν k t)

def rawPacket (k : ℕ) : ScalarField 2 := fun t X =>
  SmoothBump.packet (radius A (k+1)) (X-center A ν tr k t)

def rawReference (k : ℕ) : ScalarField 2 := fun t X => weight A ν k t*rawPacket A ν tr k t X

def reference (k : ℕ) : ScalarField 2 := extend (rawReference A ν tr k)

@[fun_prop] theorem contDiff_center (k : ℕ) : ContDiff ℝ ∞ (center A ν tr k) :=
  (ChartTrace.contDiff_route A tr (k+1)).comp (contDiff_clock A ν k)

@[fun_prop] theorem contDiff_rawPacket (k : ℕ) : ContDiff ℝ ∞ (uncurry (rawPacket A ν tr k)) :=
  (SmoothBump.contDiff_packet _).comp (contDiff_snd.sub ((contDiff_center A ν tr k).comp contDiff_fst))

@[fun_prop] theorem contDiff_rawReference (k : ℕ) : ContDiff ℝ ∞ (uncurry (rawReference A ν tr k)) :=
  ((contDiff_weight A ν k).comp contDiff_fst).mul (contDiff_rawPacket A ν tr k)

end VelocityDetection.BurstBlock
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_PeriodicMild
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

abbrev E (a : ℕ) := compatibleJets 2 a

abbrev TimeCurve (T : ℝ) (a : ℕ) := Curve T (E a)

end VelocityDetection.PeriodicMild
end

noncomputable section
namespace VelocityDetection.PeriodicMild
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open scoped Topology ContDiff ZeroAtInfty BigOperators
open HeatKernels PeriodicSpace.Jets WeakVolterra
variable {T : ℝ} {a : ℕ} (hT : 0 ≤ T) {ν : ℝ} (hν : 0 < ν)
variable (W : Fin 2 → TimeCurve T a)

def driftKernel (s r : ℝ) : E a →L[ℝ] E a :=
  -∑ i : Fin 2, (heatGradient ν s i).comp (productL 2 a (extend hT (W i) r))

end VelocityDetection.PeriodicMild
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_PeriodicSpaceOfPeriodicCurve
attribute [-simp] _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_restrict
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

def ofPeriodicCurve (a : ℕ) {f : ScalarField 2}
    (hf : ContDiff ℝ ∞ (uncurry f)) (hp : ∀ t, FactorsThrough (f t) cover) (t : ℝ) :
    compatibleJets 2 a := ofSmoothPeriodic a (f t)
      (hf.comp (contDiff_const.prodMk contDiff_id)) (hp t)

@[simp] theorem value_ofPeriodicCurve (a : ℕ) {f : ScalarField 2}
    (hf : ContDiff ℝ ∞ (uncurry f)) (hp : ∀ t, FactorsThrough (f t) cover) (t : ℝ) :
    value (ofPeriodicCurve a hf hp t) = f t :=
  value_ofSmoothPeriodic _ _ _ _

@[simp] theorem restrict_ofPeriodicCurve {a b : ℕ} (hab : a ≤ b) {f : ScalarField 2}
    (hf : ContDiff ℝ ∞ (uncurry f)) (hp : ∀ t, FactorsThrough (f t) cover) (t : ℝ) :
    restrict hab (ofPeriodicCurve b hf hp t) = ofPeriodicCurve a hf hp t := by
  apply value_injective
  simp only [restrict_value, value_ofPeriodicCurve]

end VelocityDetection.PeriodicSpace.Jets
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_TimeBlocks
attribute [-instance] _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets
attribute [-simp] _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_restrict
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

structure Family where
  term : ℕ → ℝ → Coord n → E
  smooth : ∀ k, ContDiff ℝ ∞ (uncurry (term k))
  before : ∀ (k : ℕ) (t : ℝ), t ≤ (k:ℝ)+1 → term k t = 0
  after : ∀ (k : ℕ) (t : ℝ), (k:ℝ)+2 ≤ t → term k t = 0

end VelocityDetection.TimeBlocks
end

noncomputable section
namespace VelocityDetection.TimeBlocks
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators
variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (F : Family (n := n) (E := E))

def total (t : ℝ) (X : Coord n) : E := ∑' k : ℕ, F.term k t X

def finiteSum (L : ℕ) (t : ℝ) (X : Coord n) : E := ∑ k ∈ Finset.range L, F.term k t X

theorem eq_finite {L : ℕ} {t : ℝ} (ht : t ≤ (L:ℝ)+1) : total F t = finiteSum F L t := by
  funext X
  apply tsum_eq_sum
  intro k hk
  have hh : L ≤ k := by simpa using hk
  have hh' : (L:ℝ) ≤ k := by exact_mod_cast hh
  exact congrFun (F.before k t (by linarith)) X

@[fun_prop] theorem contDiff_total : ContDiff ℝ ∞ (uncurry (total F)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  obtain ⟨L,hL⟩ := exists_nat_gt p.1
  have hh : ContDiff ℝ ∞ (uncurry (finiteSum F L)) := by
    change ContDiff ℝ ∞ (fun q : ℝ × Coord n => ∑ k ∈ Finset.range L, F.term k q.1 q.2)
    exact ContDiff.sum (fun k _ => F.smooth k)
  apply hh.contDiffAt.congr_of_eventuallyEq
  have hv : ∀ᶠ q : ℝ × Coord n in 𝓝 p, q.1 < L :=
    (isOpen_lt continuous_fst continuous_const).mem_nhds hL
  exact hv.mono (fun q hq => congrFun (eq_finite F (by linarith : q.1 ≤ (L:ℝ)+1)) q.2)

theorem periodic (hp : ∀ k t, FactorsThrough (F.term k t) PeriodicSpace.cover) (t : ℝ) :
    FactorsThrough (total F t) PeriodicSpace.cover := by
  intro X Y hXY
  exact tsum_congr (fun k => hp k t hXY)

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

theorem localTime_before (hν : 0 ≤ ν) (k : ℕ) {t : ℝ} (ht : t ≤ (k:ℝ)+1) :
    localTime A ν k t ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (duration_pos A ν hν k).le

theorem localTime_after (hν : 0 ≤ ν) (k : ℕ) {t : ℝ} (ht : (k:ℝ)+2 ≤ t) :
    1 ≤ localTime A ν k t := by
  apply (le_div_iff₀ (duration_pos A ν hν k)).mpr
  linarith [duration_small A ν hν k]

end VelocityDetection.BurstTotal
end

end OAI
end


