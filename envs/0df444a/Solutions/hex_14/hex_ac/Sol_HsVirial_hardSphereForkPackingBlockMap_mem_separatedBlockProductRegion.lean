-- Prove2me | solution 1 for HsVirial.hardSphereForkPackingBlockMap_mem_separatedBlockProductRegion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:56:21.494832+00:00
-- url     : https://prove2.me/submissions/ab6789aa-5d03-4aba-892d-0a7d318e00e7

import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Definitions.hex_c6.hex_df.Def_HardSphereForkPackingCoordinates
import Theorems.hex_99.hex_d9.Thm_HsVirial_hardSphereForkPackingBlockMap_fst_member_apply
import Theorems.hex_54.hex_7c.Thm_HsVirial_hardSphereForkPackingBlockMap_snd_member_apply
import Theorems.hex_3b.hex_da.Thm_HsVirial_hardSphereForkPackingBlockMap_complement_apply
import Theorems.hex_25.hex_8d.Thm_HsVirial_coe_graphEdgeFinset
import Theorems.hex_9f.hex_47.Thm_HsVirial_graphicMatroid_ground
import Theorems.hex_ea.hex_a0.Thm_HsVirial_hardSphereActiveExact_mk
import Theorems.hex_b9.hex_41.Thm_HsVirial_hardSphereActive_mk
import Theorems.hex_87.hex_ac.Thm_HsVirial_hardSphereEdgeDistance_mk
import Theorems.hex_a3.hex_dd.Thm_HsVirial_hardSpherePosition_free
import Theorems.hex_7b.hex_ae.Thm_HsVirial_hardSpherePosition_zero
import Theorems.hex_eb.hex_17.Thm_HsVirial_hardSphereTreeDifferencePositionMap_apply
import Theorems.hex_e7.hex_de.Thm_HsVirial_hardSphereTreeDifference_norm_lt_one
import Theorems.hex_d2.hex_c5.Thm_HsVirial_hardSphere_treeRegion_mem_separatedPair_of_mem_forkAvoidance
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
theorem _root_.solution {k : Nat}
    [NeZero k] {T : Finset (Sym2 (Fin k))}
    {P : Finset (HardSphereForkTriple k)}
    (hT : T ∈ treeUniverse (V := Fin k))
    (hP : hardSphereForkPacking T P)
    {r : HardSphereConfiguration k 3}
    (hr : r ∈ hardSphereTreeRegion T)
    (hrAvoid : r ∈ hardSphereForkAvoidanceRegion T P) :
    hardSphereForkPackingBlockMap hT hP r ∈
      hardSphereSeparatedBlockProductRegion P.card
        (hardSphereForkPackingComplementCard hT hP) := by
  rw [hardSphereSeparatedBlockProductRegion]
  constructor
  · rw [hardSphereSeparatedPairProductRegion]
    intro i
    rw [hardSphereSeparatedPairRegion]
    simp only [Set.mem_setOf_eq]
    rw [hardSphereForkPackingBlockMap_fst_member_apply,
      hardSphereForkPackingBlockMap_snd_member_apply]
    simpa [hardSphereForkRelativePair, hardSphereSeparatedPairRegion,
      hardSphereForkMemberVertex, mem_ball_iff_norm, sub_zero] using
      (hardSphere_treeRegion_mem_separatedPair_of_mem_forkAvoidance hP hr hrAvoid
        (P.equivFin.symm i).property)
  · rw [hardSphereProductBallRegion]
    intro i
    rw [hardSphereForkPackingBlockMap_complement_apply]
    rw [hardSphereTreeDifferencePositionMap_apply]
    rw [mem_ball_iff_norm]
    simpa [sub_zero] using
      (hardSphereTreeDifference_norm_lt_one hT hr
        (hardSphereForkPackingIndexEquiv hT hP
          (Fin.natAdd (P.card * 2) i)))
end HsVirial
