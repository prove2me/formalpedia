-- Prove2me | solution 1 for FD1D.V5.ContinuousProcess.processLaw_eq_product
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:39:14.479444+00:00
-- url     : https://prove2.me/submissions/2262939f-6cbe-4e6a-8ed8-592d2e144bc7

import Definitions.hex_c3.hex_e0.Def_FD1D_V5_ContinuousState
import Definitions.hex_67.hex_63.Def_FD1D_KernelBridge
import Definitions.hex_3b.hex_72.Def_FD1D_V5_Process
import Definitions.hex_a8.hex_63.Def_FD1D_TrajectoryBridge
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Definitions.hex_f6.hex_6b.Def_FD1D_V5_ContinuousProcess
import Theorems.hex_66.hex_59.Thm_FD1D_V5_ContinuousProcess_processKernel_comp_product

set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal ProbabilityTheory unitInterval
open FD1D.V5 FD1D.V5.ContinuousProcess
variable {L m : ℕ}
namespace FD1D.V5.ContinuousProcess
theorem _root_.solution
    (a : ℝ) (fallback : Fin m) (t : ℕ) :
    processLaw (L := L) a fallback t =
      (spatialLaw (L := L) a fallback t).prod noiseLaw := by
  induction t with
  | zero =>
      rfl
  | succ t ih =>
      rw [processLaw, TrajectoryBridge.iterateLaw_succ]
      change
        processKernel (L := L) a fallback ∘ₘ
            processLaw (L := L) a fallback t =
          (spatialLaw (L := L) a fallback (t + 1)).prod noiseLaw
      rw [ih, processKernel_comp_product, spatialLaw_succ]
end FD1D.V5.ContinuousProcess
