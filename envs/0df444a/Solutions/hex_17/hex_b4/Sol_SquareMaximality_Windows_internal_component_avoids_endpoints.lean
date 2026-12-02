-- Prove2me | solution 1 for SquareMaximality.Windows.internal_component_avoids_endpoints
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:10:58.280752+00:00
-- url     : https://prove2.me/submissions/ffc8d56d-1ed0-420c-8243-40f2dc7d2c6b

import Mathlib
import Definitions.hex_3b.hex_e6.Def_SquareMaximality_Windows
import Theorems.hex_fc.hex_17.Thm_SquareMaximality_Windows_mem_rightBoundaryRun
import Theorems.hex_66.hex_93.Thm_SquareMaximality_Windows_mem_internalRunStarts
import Theorems.hex_5f.hex_c0.Thm_SquareMaximality_Windows_mem_intervalComponent
attribute [local simp] SquareMaximality.Windows.mem_rightBoundaryRun
attribute [local simp] SquareMaximality.Windows.mem_internalRunStarts
attribute [local simp] SquareMaximality.Windows.mem_intervalComponent

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Windows
namespace SquareMaximality.Windows
theorem _root_.solution {L a : ℕ} {B : Finset ℕ}
    (ha : a ∈ internalRunStarts L B) :
    0 ∉ intervalComponent L B a ∧ L ∉ intervalComponent L B a := by
  rw [mem_internalRunStarts] at ha
  constructor
  · intro h0
    rw [mem_intervalComponent] at h0
    omega
  · intro hL
    rw [mem_intervalComponent] at hL
    exact ha.2.2.2.2 (mem_rightBoundaryRun.mpr ⟨ha.1, hL.2.2⟩)
end SquareMaximality.Windows
