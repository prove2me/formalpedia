-- Prove2me | solution 1 for HsVirial.sumNat_append
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:54:51.875013+00:00
-- url     : https://prove2.me/submissions/9dd14a62-c24a-447e-89b3-a5ef4d299e75

import Definitions.hex_05.hex_6e.Def_GraphicMatroid
import Definitions.hex_44.hex_59.Def_NBCVolume
import Theorems.hex_25.hex_8d.Thm_HsVirial_coe_graphEdgeFinset
import Theorems.hex_9f.hex_47.Thm_HsVirial_graphicMatroid_ground
import Theorems.hex_a1.hex_9c.Thm_HsVirial_mem_cycleEdgeFinset
import Theorems.hex_b0.hex_86.Thm_HsVirial_mem_graphEdgeFinset
attribute [local simp] HsVirial.coe_graphEdgeFinset
attribute [local simp] HsVirial.graphicMatroid_ground
attribute [local simp] HsVirial.mem_cycleEdgeFinset
attribute [local simp] HsVirial.mem_graphEdgeFinset



set_option autoImplicit true
open HsVirial
namespace HsVirial
theorem _root_.solution {as bs : List Nat} :
    sumNat (as ++ bs) = sumNat as + sumNat bs := by
  induction as with
  | nil => simp [sumNat]
  | cons a as ih =>
      simp [sumNat, ih, Nat.add_assoc]
end HsVirial
