-- Prove2me | solution 1 for E607.collinearSym2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:24:37.371309+00:00
-- url     : https://prove2.me/submissions/9e0492c3-eb60-4dd5-8dd6-3ae2485236d4

module
public import Mathlib
public import Definitions.hex_ea.hex_de.Def_Erdos607_Solution

set_option autoImplicit true
@[expose] public section
open Set Finset
attribute [instance] Classical.propDecidable
open E607
namespace E607
theorem _root_.solution (p q r : ℝ × ℝ) : collinear p q r ↔ collinear q p r := by
  simp only [collinear]
  constructor <;> intro h <;> ring_nf at h ⊢ <;> linarith
end E607
