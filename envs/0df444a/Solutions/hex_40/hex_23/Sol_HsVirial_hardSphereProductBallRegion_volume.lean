-- Prove2me | solution 1 for HsVirial.hardSphereProductBallRegion_volume
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:31:29.403755+00:00
-- url     : https://prove2.me/submissions/ba508b6b-93f1-44ef-913e-73f2cd88ec59

import Definitions.hex_4c.hex_4d.Def_HardSphereFork
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Definitions.hex_e2.hex_f4.Def_HardSphereGeometry
import Theorems.hex_25.hex_8d.Thm_HsVirial_coe_graphEdgeFinset
import Theorems.hex_9f.hex_47.Thm_HsVirial_graphicMatroid_ground
import Theorems.hex_ea.hex_a0.Thm_HsVirial_hardSphereActiveExact_mk
import Theorems.hex_b9.hex_41.Thm_HsVirial_hardSphereActive_mk
import Theorems.hex_87.hex_ac.Thm_HsVirial_hardSphereEdgeDistance_mk
import Theorems.hex_a3.hex_dd.Thm_HsVirial_hardSpherePosition_free
import Theorems.hex_7b.hex_ae.Thm_HsVirial_hardSpherePosition_zero
import Theorems.hex_a1.hex_9c.Thm_HsVirial_mem_cycleEdgeFinset
import Theorems.hex_b0.hex_86.Thm_HsVirial_mem_graphEdgeFinset
attribute [local simp] HsVirial.coe_graphEdgeFinset
attribute [local simp] HsVirial.graphicMatroid_ground
attribute [local simp] HsVirial.hardSphereActiveExact_mk
attribute [local simp] HsVirial.hardSphereActive_mk
attribute [local simp] HsVirial.hardSphereEdgeDistance_mk
attribute [local simp] HsVirial.hardSpherePosition_free
attribute [local simp] HsVirial.hardSpherePosition_zero
attribute [local simp] HsVirial.mem_cycleEdgeFinset
attribute [local simp] HsVirial.mem_graphEdgeFinset



set_option autoImplicit true
open HsVirial
open Set
open MeasureTheory
open intervalIntegral
open scoped Interval
noncomputable section
namespace HsVirial
theorem _root_.solution (n : Nat) :
    (volume : Measure (Fin n → HSPosition 3)).real
        (hardSphereProductBallRegion n) = hardSphereKappa ^ n := by
  change (volume (hardSphereProductBallRegion n)).toReal = _
  have hregion : hardSphereProductBallRegion n =
      Set.univ.pi (fun _ : Fin n => Metric.ball (0 : HSPosition 3) 1) := by
    ext r
    simp [hardSphereProductBallRegion]
  rw [hregion]
  rw [volume_pi_pi]
  rw [ENNReal.toReal_prod]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rfl
end HsVirial
