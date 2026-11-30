-- Prove2me | solution 1 for HsVirial.hardSphereForkPackingComplementCard_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:53:38.293647+00:00
-- url     : https://prove2.me/submissions/696cb1a4-bcdc-40d7-8cee-49ceb04fac96

import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Definitions.hex_c6.hex_df.Def_HardSphereForkPackingCoordinates
import Theorems.hex_2e.hex_55.Thm_HsVirial_hardSphereForkPackingSelectedIndices_card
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
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    {P : Finset (HardSphereForkTriple k)}
    {hT : T ∈ treeUniverse (V := Fin k)}
    (hP : hardSphereForkPacking T P) :
    hardSphereForkPackingComplementCard hT hP =
      (k - 1) - P.card * 2 := by
  unfold hardSphereForkPackingComplementCard
  rw [Fintype.card_subtype_compl]
  simp only [Fintype.card_fin]
  rw [show Fintype.card {i : Fin (k - 1) //
      i ∈ hardSphereForkPackingSelectedIndices hT hP} =
      (hardSphereForkPackingSelectedIndices hT hP).card by simp,
    hardSphereForkPackingSelectedIndices_card (hT := hT) hP]
end HsVirial
