-- Prove2me | solution 1 for PaperI.Split.degree_sum_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:52:22.311005+00:00
-- url     : https://prove2.me/submissions/6c6b234b-55b8-439a-9a9f-f4e1153f595a

module
public import Mathlib
public import Definitions.hex_a5.hex_42.Def_ErdosPaperI_FiniteLPDuality
public import Definitions.hex_7e.hex_b7.Def_ErdosPaperI_Statement
public import Theorems.hex_fc.hex_db.Thm_ErdosPaperI_FiniteLP_toE_apply
attribute [local simp] ErdosPaperI.FiniteLP.toE_apply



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
theorem _root_.solution : ∑ v : G.ι, (G.N v).card = G.bge2 + G.b1 := by
  unfold Split.bge2 Split.b1;
  rw [ Finset.sum_filter, Finset.card_filter ];
  simpa only [ ← Finset.sum_add_distrib ] using Finset.sum_congr rfl fun x _ => by rcases Finset.card ( G.N x ) with ( _ | _ | n ) <;> simp +arith +decide
end PaperI.Split
