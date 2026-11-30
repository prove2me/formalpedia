-- Prove2me | solution 1 for PaperI.Split.mr_le_mcov_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:57:12.309404+00:00
-- url     : https://prove2.me/submissions/bd4b7bb7-1e82-40f7-961a-8af9568e347d

module
public import Mathlib
public import Definitions.hex_a5.hex_42.Def_ErdosPaperI_FiniteLPDuality
public import Definitions.hex_7e.hex_b7.Def_ErdosPaperI_Statement
public import Theorems.hex_94.hex_c9.Thm_PaperI_Split_kappa_nonneg
public import Theorems.hex_5a.hex_02.Thm_PaperI_Split_residualCover_one
public import Theorems.hex_e2.hex_b9.Thm_PaperI_Split_residual_of_mem_Hi
public import Theorems.hex_ae.hex_1b.Thm_PaperI_Split_residual_of_not_mem_Hi
public import Theorems.hex_cc.hex_90.Thm_PaperI_Split_Mr_set_bddBelow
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
    G.Mr ≤ G.Mcov - ∑ e ∈ Hi G, (1 - kappa G e) := by
  refine' le_sub_iff_add_le.mpr ( le_csInf _ _ );
  · exact ⟨ _, ⟨ fun _ => 1, residualCover_one G, rfl ⟩ ⟩;
  · rintro _ ⟨ z, hz, rfl ⟩;
    refine' add_le_of_le_sub_right _;
    refine' le_trans ( csInf_le _ ⟨ z, _, _, rfl ⟩ ) _;
    · exact Mr_set_bddBelow G;
    · exact fun e => hz.1 e |>.1;
    · exact hz.2;
    · have h_split_sum : ∑ e, (1 - G.kappa e) * z e - ∑ e, G.residual e * z e = ∑ e ∈ G.Hi, (1 - G.kappa e) * z e := by
        rw [ ← Finset.sum_sub_distrib ];
        rw [ ← Finset.sum_subset ( Finset.subset_univ G.Hi ) ];
        · exact Finset.sum_congr rfl fun x hx => by rw [ residual_of_mem_Hi G x hx ] ; ring;
        · simp +contextual [ residual_of_not_mem_Hi ];
      linarith [ show ∑ e ∈ G.Hi, ( 1 - G.kappa e ) ≤ ∑ e ∈ G.Hi, ( 1 - G.kappa e ) * z e from Finset.sum_le_sum fun e he => by nlinarith [ hz.1 e, hz.2, Finset.mem_filter.mp he, G.kappa_nonneg e ] ]
end PaperI.Split
