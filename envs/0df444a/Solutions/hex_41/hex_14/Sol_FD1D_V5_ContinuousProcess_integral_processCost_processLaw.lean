-- Prove2me | solution 1 for FD1D.V5.ContinuousProcess.integral_processCost_processLaw
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:46:59.995349+00:00
-- url     : https://prove2.me/submissions/a2ef009b-5b0c-497a-800f-9f3f350b6387

import Definitions.hex_c3.hex_e0.Def_FD1D_V5_ContinuousState
import Definitions.hex_67.hex_63.Def_FD1D_KernelBridge
import Definitions.hex_3b.hex_72.Def_FD1D_V5_Process
import Definitions.hex_a8.hex_63.Def_FD1D_TrajectoryBridge
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Definitions.hex_f6.hex_6b.Def_FD1D_V5_ContinuousProcess
import Theorems.hex_05.hex_5d.Thm_FD1D_V5_ContinuousProcess_processLaw_eq_product
import Theorems.hex_89.hex_45.Thm_FD1D_V5_ContinuousProcess_processCost_integrable
import Theorems.hex_a2.hex_07.Thm_FD1D_V5_ContinuousProcess_integral_processCost_noise_eq_actualConfigurationCost

set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal ProbabilityTheory unitInterval
open FD1D.V5 FD1D.V5.ContinuousProcess
variable {L m : ℕ}
namespace FD1D.V5.ContinuousProcess
theorem _root_.solution
    (a : ℝ) (hm : 0 < m)
    (fallback : Fin m) (t : ℕ) :
    (∫ z : ProcessState m,
        processCost L a (SupplyConfiguration.canonicalFallback hm) z
          ∂processLaw (L := L) a fallback t) =
      ∫ s : SpatialState m,
        Dynamics.actualConfigurationCost
          a hm (toConfiguration L s)
          ∂spatialLaw (L := L) a fallback t := by
  rw [processLaw_eq_product]
  have hprod :
      Integrable
        (processCost L a (SupplyConfiguration.canonicalFallback hm))
        ((spatialLaw (L := L) a fallback t).prod noiseLaw) :=
    processCost_integrable L a
      (SupplyConfiguration.canonicalFallback hm) _
  rw [integral_prod _ hprod]
  apply integral_congr_ae
  filter_upwards with s
  exact integral_processCost_noise_eq_actualConfigurationCost L a hm s
end FD1D.V5.ContinuousProcess
