-- Prove2me | solution 1 for HsVirial.measurableSet_hardSphereForkPackingSeparatedRegion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:57:49.207126+00:00
-- url     : https://prove2.me/submissions/3f1a0956-7257-4f13-b9bf-4d4e11378ef9

import Definitions.hex_74.hex_a0.Def_HardSphereTreeEdges
import Definitions.hex_f0.hex_0d.Def_HardSphereCompound
import Theorems.hex_25.hex_8d.Thm_HsVirial_coe_graphEdgeFinset
import Theorems.hex_f8.hex_05.Thm_HsVirial_continuous_hardSpherePosition
import Theorems.hex_9f.hex_47.Thm_HsVirial_graphicMatroid_ground
import Theorems.hex_ea.hex_a0.Thm_HsVirial_hardSphereActiveExact_mk
import Theorems.hex_b9.hex_41.Thm_HsVirial_hardSphereActive_mk
import Theorems.hex_87.hex_ac.Thm_HsVirial_hardSphereEdgeDistance_mk
import Theorems.hex_a3.hex_dd.Thm_HsVirial_hardSpherePosition_free
import Theorems.hex_7b.hex_ae.Thm_HsVirial_hardSpherePosition_zero
import Theorems.hex_8e.hex_06.Thm_HsVirial_measurableSet_hardSphereSeparatedPairRegion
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
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution {k : Nat} [NeZero k]
    (P : Finset (HardSphereForkTriple k)) :
    MeasurableSet (hardSphereForkPackingSeparatedRegion P) := by
  rw [show hardSphereForkPackingSeparatedRegion P =
      ⋂ f ∈ P, (fun r : HardSphereConfiguration k 3 =>
        hardSphereForkRelativePair r f.1 f.2.1 f.2.2) ⁻¹'
          hardSphereSeparatedPairRegion by
    ext r
    simp [hardSphereForkPackingSeparatedRegion]]
  exact P.measurableSet_biInter (fun f hf =>
    MeasurableSet.preimage measurableSet_hardSphereSeparatedPairRegion
      (((((continuous_hardSpherePosition (k := k) (d := 3) f.2.1).sub
        (continuous_hardSpherePosition (k := k) (d := 3) f.1)).prodMk
        ((continuous_hardSpherePosition (k := k) (d := 3) f.2.2).sub
          (continuous_hardSpherePosition (k := k) (d := 3) f.1))).measurable)))
end HsVirial
