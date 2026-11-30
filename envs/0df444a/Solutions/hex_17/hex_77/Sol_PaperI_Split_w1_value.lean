-- Prove2me | solution 1 for PaperI.Split.w1_value
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:53:55.572236+00:00
-- url     : https://prove2.me/submissions/49665eba-5c49-4844-90e1-2cb214c72131

module
public import Mathlib
public import Definitions.hex_a5.hex_42.Def_ErdosPaperI_FiniteLPDuality
public import Definitions.hex_7e.hex_b7.Def_ErdosPaperI_Statement
public import Theorems.hex_e4.hex_c7.Thm_PaperI_Split_cliqueEdge_load_eq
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
theorem _root_.solution :
    (∑ T, w1 G T) = ∑ e : CliqueEdge G, min (kappa G e) 1 := by
  set_option backward.isDefEq.respectTransparency false in
  rw [ ← Finset.sum_congr rfl fun e _ => cliqueEdge_load_eq G e ];
  have h_split_sum : ∑ T, G.w1 T = ∑ e : CliqueEdge G, ∑ T, if G.edgeMem (Sum.inl e) T then G.w1 T else 0 := by
    have h_split_sum : ∀ T : Triangle G, G.w1 T = ∑ e : CliqueEdge G, if G.edgeMem (Sum.inl e) T then G.w1 T else 0 := by
      intro T; rcases T with ( ⟨ ⟨ i, j, k ⟩, hij, hjk ⟩ | ⟨ ⟨ v, x, y ⟩, hxy, hx, hy ⟩ ) <;> simp +decide [ Split.w1, Split.edgeMem ] ;
      rw [ Finset.sum_eq_single ⟨ ( x, y ), hxy ⟩ ] <;> aesop;
    rw [ Finset.sum_congr rfl fun T _ => h_split_sum T, Finset.sum_comm ];
  simpa only [ Finset.sum_filter ] using h_split_sum
end PaperI.Split
