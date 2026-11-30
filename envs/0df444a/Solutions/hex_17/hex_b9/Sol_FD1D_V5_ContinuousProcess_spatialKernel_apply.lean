-- Prove2me | solution 1 for FD1D.V5.ContinuousProcess.spatialKernel_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:07:15.993253+00:00
-- url     : https://prove2.me/submissions/5ac6e4af-0e3e-4279-8e09-9f2ba0811700

import Definitions.hex_c3.hex_e0.Def_FD1D_V5_ContinuousState
import Definitions.hex_67.hex_63.Def_FD1D_KernelBridge
import Definitions.hex_3b.hex_72.Def_FD1D_V5_Process
import Definitions.hex_a8.hex_63.Def_FD1D_TrajectoryBridge
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Definitions.hex_f6.hex_6b.Def_FD1D_V5_ContinuousProcess
import Theorems.hex_c8.hex_b4.Thm_FD1D_V5_spatialStep_measurable


set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal ProbabilityTheory unitInterval
open FD1D.V5 FD1D.V5.ContinuousProcess
variable {L m : ℕ}
namespace FD1D.V5.ContinuousProcess
theorem _root_.solution
    (a : ℝ) (fallback : Fin m) (s : SpatialState m) :
    spatialKernel (L := L) a fallback s =
      Measure.map (spatialStep L a fallback s) noiseLaw := by
  rw [spatialKernel, Kernel.map_apply
    (Kernel.id ×ₖ Kernel.const (SpatialState m) noiseLaw)
    (spatialStep_measurable L a fallback)]
  rw [Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
    Measure.dirac_prod]
  rw [Measure.map_map
    (spatialStep_measurable L a fallback)
    measurable_prodMk_left]
  rfl
end FD1D.V5.ContinuousProcess
