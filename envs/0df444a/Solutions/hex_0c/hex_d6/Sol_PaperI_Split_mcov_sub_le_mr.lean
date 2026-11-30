-- Prove2me | solution 1 for PaperI.Split.mcov_sub_le_mr
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:57:10.653542+00:00
-- url     : https://prove2.me/submissions/3be4a09a-6f34-4708-ae47-beb9ef6b3761

module
public import Mathlib
public import Definitions.hex_a5.hex_42.Def_ErdosPaperI_FiniteLPDuality
public import Definitions.hex_7e.hex_b7.Def_ErdosPaperI_Statement
public import Theorems.hex_e2.hex_b9.Thm_PaperI_Split_residual_of_mem_Hi
public import Theorems.hex_ae.hex_1b.Thm_PaperI_Split_residual_of_not_mem_Hi
public import Theorems.hex_5a.hex_69.Thm_PaperI_Split_cover_min_one
public import Theorems.hex_6e.hex_fe.Thm_PaperI_Split_Mcov_set_bddBelow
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
    G.Mcov - ∑ e ∈ Hi G, (1 - kappa G e) ≤ G.Mr := by
  set_option backward.isDefEq.respectTransparency false in
  -- Let `a = ∑ e, residual G e * x e`, `hx0 : ∀ e, 0 ≤ x e`, `hcov` the cover.
  have h_all_x : ∀ x : CliqueEdge G → ℝ, (∀ e, 0 ≤ x e) → (∀ t : CliqueTri G, 1 ≤ ∑ e ∈ Finset.univ.filter (fun e => edgeMem G (Sum.inl e) (Sum.inl t)), x e) → G.Mcov - ∑ e ∈ Hi G, (1 - kappa G e) ≤ ∑ e, residual G e * x e := by
    intro x hx_nonneg hx_cover
    set z : CliqueEdge G → ℝ := fun e => if e ∈ Hi G then 1 else min (x e) 1;
    -- Show that `z` is a residual cover.
    have hz_cover : ResidualCover G z := by
      constructor;
      · aesop;
      · intro t;
        refine' le_trans _ ( Finset.sum_le_sum fun e he => show z e ≥ min ( x e ) 1 from _ );
        · convert cover_min_one G hx_nonneg hx_cover t using 1;
        · grind;
    -- Then `Mcov ≤ ∑ e, (1 - kappa G e) * z e` by `csInf_le` (use `Mcov_set_bddBelow G`).
    have hMcov_le : G.Mcov ≤ ∑ e, (1 - kappa G e) * z e := by
      exact csInf_le ( Mcov_set_bddBelow G ) ⟨ z, hz_cover, rfl ⟩;
    -- Split `∑ e, (1 - kappa G e) * z e` over `Hi G` and complement.
    have h_split : ∑ e, (1 - kappa G e) * z e = ∑ e ∈ Hi G, (1 - kappa G e) + ∑ e ∈ Finset.univ \ Hi G, (1 - kappa G e) * min (x e) 1 := by
      simp +zetaDelta at *;
      simp +decide [ Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.filter_not ];
    -- Also `a = ∑ e, residual G e * x e`; split over `Hi G`: on `e ∈ Hi G` residual = 0, on `e ∉ Hi G` residual = `1 - kappa G e`.
    have h_split_x : ∑ e, residual G e * x e = ∑ e ∈ Finset.univ \ Hi G, (1 - kappa G e) * x e := by
      rw [ ← Finset.sum_subset ( Finset.subset_univ ( Finset.univ \ G.Hi ) ) ];
      · exact Finset.sum_congr rfl fun e he => by rw [ residual_of_not_mem_Hi G e ( Finset.mem_sdiff.mp he |>.2 ) ] ;
      · simp +contextual [ residual_of_mem_Hi ];
    linarith [ show ∑ e ∈ Finset.univ \ G.Hi, ( 1 - G.kappa e ) * min ( x e ) 1 ≤ ∑ e ∈ Finset.univ \ G.Hi, ( 1 - G.kappa e ) * x e from Finset.sum_le_sum fun e he => mul_le_mul_of_nonneg_left ( min_le_left _ _ ) ( sub_nonneg.mpr <| le_of_not_ge fun h => Finset.mem_sdiff.mp he |>.2 <| Finset.mem_filter.mpr ⟨ Finset.mem_univ _, h ⟩ ) ];
  refine' le_csInf _ _;
  · refine' ⟨ _, ⟨ fun _ => 1, _, _, rfl ⟩ ⟩ <;> norm_num;
    intro a b c hab hbc; use ⟨ ( a, b ), hab ⟩ ; simp +decide [ edgeMem ] ;
  · rintro _ ⟨ x, hx₁, hx₂, rfl ⟩ ; exact h_all_x x hx₁ hx₂;
end PaperI.Split
