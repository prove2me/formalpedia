-- Prove2me | solution 1 for ThreeFlow.root_five_arith
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:47:08.769427+00:00
-- url     : https://prove2.me/submissions/d8cfcf50-7994-4786-9236-d70326a604dd

module
public import Definitions.hex_bc.hex_6e.Def_ThreeFlowLib_ThreeFlowFive
public import Definitions.hex_bb.hex_76.Def_ThreeFlowLib_ThreeFlowStuck
public import Theorems.hex_6e.hex_26.Thm_ThreeFlow_rootOK_le


set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
namespace ThreeFlow
theorem _root_.solution {d : ℕ} {b : ZMod 3} (h : RootOK d b) (h' : ¬ Deficient d b)
    (hb : b = (d : ZMod 3)) : d = 5 ∧ b = -1 := by
  have hd := rootOK_le h
  unfold RootOK at h
  unfold Deficient at h'
  subst hb
  interval_cases d <;> revert h h' <;> decide
end ThreeFlow
