-- Prove2me | solution 1 for FD1D.V5.ContinuousProcess.trajectoryLaw_count_marginal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:46:52.139145+00:00
-- url     : https://prove2.me/submissions/c6c28d8f-bd2b-4148-9a6e-015aae47bad6

import Definitions.hex_c3.hex_e0.Def_FD1D_V5_ContinuousState
import Definitions.hex_67.hex_63.Def_FD1D_KernelBridge
import Definitions.hex_3b.hex_72.Def_FD1D_V5_Process
import Definitions.hex_a8.hex_63.Def_FD1D_TrajectoryBridge
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Definitions.hex_f6.hex_6b.Def_FD1D_V5_ContinuousProcess
import Theorems.hex_1d.hex_cd.Thm_FD1D_V5_ContinuousProcess_map_spatialCount_spatialLaw
import Theorems.hex_05.hex_5d.Thm_FD1D_V5_ContinuousProcess_processLaw_eq_product
import Theorems.hex_bd.hex_ba.Thm_FD1D_V5_ContinuousProcess_trajectoryLaw_marginal
import Theorems.hex_d2.hex_c9.Thm_FD1D_TrajectoryBridge_trajectoryLaw_marginal
import Theorems.hex_e4.hex_1a.Thm_FD1D_V5_spatialCount_measurable


set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal ProbabilityTheory unitInterval
open FD1D.V5 FD1D.V5.ContinuousProcess
variable {L m : ℕ}
namespace FD1D.V5.ContinuousProcess
theorem _root_.solution
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (fallback : Fin m) (t : ℕ) :
    Measure.map
        (fun path : ℕ → ProcessState m =>
          spatialCount L (path t).1)
        (trajectoryLaw (L := L) a fallback) =
      ((Dynamics.kernel
        (L := L) (m := m) a ha hm).iterate t
          (refreshedLaw L m)).toMeasure := by
  have hrewrite :
      Measure.map
          (fun path : ℕ → ProcessState m =>
            spatialCount L (path t).1)
          (trajectoryLaw (L := L) a fallback) =
        Measure.map (spatialCount L)
          (Measure.map Prod.fst
            (Measure.map (fun path : ℕ → ProcessState m => path t)
              (trajectoryLaw (L := L) a fallback))) := by
    symm
    rw [Measure.map_map (spatialCount_measurable L) measurable_fst]
    rw [Measure.map_map
      ((spatialCount_measurable L).comp measurable_fst)
      (measurable_pi_apply t)]
    rfl
  rw [hrewrite]
  rw [trajectoryLaw_marginal]
  rw [processLaw_eq_product]
  rw [Measure.map_fst_prod, measure_univ, one_smul]
  exact map_spatialCount_spatialLaw a ha hm fallback t
end FD1D.V5.ContinuousProcess
