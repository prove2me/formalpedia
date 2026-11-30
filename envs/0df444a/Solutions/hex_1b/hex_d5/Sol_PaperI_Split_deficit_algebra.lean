-- Prove2me | solution 1 for PaperI.Split.deficit_algebra
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:59:37.50104+00:00
-- url     : https://prove2.me/submissions/520545d5-f9cc-4b8f-85d4-2c91cab22c31

module
public import Mathlib
public import Definitions.hex_a5.hex_42.Def_ErdosPaperI_FiniteLPDuality
public import Definitions.hex_7e.hex_b7.Def_ErdosPaperI_Statement
public import Theorems.hex_8d.hex_d5.Thm_PaperI_Split_load_identity
public import Theorems.hex_1d.hex_21.Thm_PaperI_Split_mr_eq
public import Theorems.hex_1a.hex_1a.Thm_PaperI_Split_deficit_split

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
theorem _root_.solution :
    (∑ e : CliqueEdge G, min (kappa G e) 1) + G.Mr = (G.bge2 : ℝ) / 2 + G.Mcov := by
  rw [mr_eq G, ← load_identity G]
  linarith [deficit_split G]
end PaperI.Split
