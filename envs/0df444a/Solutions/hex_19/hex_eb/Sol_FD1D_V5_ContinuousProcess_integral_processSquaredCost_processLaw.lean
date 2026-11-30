-- Prove2me | solution 1 for FD1D.V5.ContinuousProcess.integral_processSquaredCost_processLaw
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:48:06.217584+00:00
-- url     : https://prove2.me/submissions/5990f6e7-27f7-4208-890c-3bb5a592869b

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
import Theorems.hex_aa.hex_63.Thm_FD1D_V5_ContinuousProcess_processSquaredCost_integrable
import Theorems.hex_62.hex_ea.Thm_FD1D_V5_ContinuousProcess_integral_processSquaredCost_noise_eq_actualConfigurationSquaredCost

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
        processSquaredCost L a
          (SupplyConfiguration.canonicalFallback hm) z
          ∂processLaw (L := L) a fallback t) =
      ∫ s : SpatialState m,
        Dynamics.actualConfigurationSquaredCost
          a hm (toConfiguration L s)
          ∂spatialLaw (L := L) a fallback t := by
  rw [processLaw_eq_product]
  have hprod :
      Integrable
        (processSquaredCost L a
          (SupplyConfiguration.canonicalFallback hm))
        ((spatialLaw (L := L) a fallback t).prod noiseLaw) :=
    processSquaredCost_integrable L a
      (SupplyConfiguration.canonicalFallback hm) _
  rw [integral_prod _ hprod]
  apply integral_congr_ae
  filter_upwards with s
  exact
    integral_processSquaredCost_noise_eq_actualConfigurationSquaredCost
      L a hm s
end FD1D.V5.ContinuousProcess
