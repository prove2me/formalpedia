-- Prove2me | solution 1 for HsVirial.sumInt_perm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:55:19.143442+00:00
-- url     : https://prove2.me/submissions/c50fb709-fd2e-481e-9675-c5b2955f28eb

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
theorem _root_.solution {as bs : List Int} (h : as.Perm bs) :
    sumInt as = sumInt bs := by
  induction h with
  | nil => rfl
  | cons a h ih =>
      simp [sumInt, ih]
  | swap a b as =>
       simp [sumInt, Int.add_left_comm]
  | trans h₁ h₂ ih₁ ih₂ =>
      exact ih₁.trans ih₂
end HsVirial
