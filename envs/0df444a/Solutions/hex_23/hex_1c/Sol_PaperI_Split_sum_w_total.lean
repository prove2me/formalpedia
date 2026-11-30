-- Prove2me | solution 1 for PaperI.Split.sum_w_total
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:53:56.044375+00:00
-- url     : https://prove2.me/submissions/498cb403-fd3b-43e9-a04f-c5ef9944ee32

module
public import Mathlib
public import Definitions.hex_a5.hex_42.Def_ErdosPaperI_FiniteLPDuality
public import Definitions.hex_7e.hex_b7.Def_ErdosPaperI_Statement
public import Theorems.hex_b0.hex_0f.Thm_PaperI_Split_card_cliqueEdges_in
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
theorem _root_.solution (S : Finset (Fin G.p)) (W : ℝ) :
    (∑ e : CliqueEdge G, (if (e.val.1 ∈ S ∧ e.val.2 ∈ S) then W else (0:ℝ)))
      = W * (S.card.choose 2 : ℝ) := by
  convert congr_arg ( fun x : ℕ => W * x ) ( card_cliqueEdges_in G S ) using 1;
  simp +decide [ mul_comm, Finset.sum_ite ]
end PaperI.Split
