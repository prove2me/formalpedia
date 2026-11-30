-- Prove2me | solution 1 for PaperI.Split.mr_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:58:28.744118+00:00
-- url     : https://prove2.me/submissions/88485d66-2452-4981-b68a-7be9ae80a855

module
public import Mathlib
public import Definitions.hex_a5.hex_42.Def_ErdosPaperI_FiniteLPDuality
public import Definitions.hex_7e.hex_b7.Def_ErdosPaperI_Statement
public import Theorems.hex_1e.hex_ee.Thm_PaperI_Split_mr_le_mcov_sub
public import Theorems.hex_0c.hex_d6.Thm_PaperI_Split_mcov_sub_le_mr

set_option autoImplicit true
@[expose] public section
public section
open PaperI
open scoped BigOperators
open Classical Finset
attribute [instance] Split.fι
open PaperI.Split
variable (G : Split)
namespace PaperI.Split
theorem _root_.solution : G.Mr = G.Mcov - ∑ e ∈ Hi G, (1 - kappa G e) :=
  le_antisymm (mr_le_mcov_sub G) (mcov_sub_le_mr G)
end PaperI.Split
