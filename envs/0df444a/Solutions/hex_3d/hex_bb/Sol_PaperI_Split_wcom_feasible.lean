-- Prove2me | solution 1 for PaperI.Split.wcom_feasible
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:56:42.306269+00:00
-- url     : https://prove2.me/submissions/1c439ba4-2e2b-4f1b-937a-dcd05317aed5

module
public import Mathlib
public import Definitions.hex_a5.hex_42.Def_ErdosPaperI_FiniteLPDuality
public import Definitions.hex_7e.hex_b7.Def_ErdosPaperI_Statement
public import Theorems.hex_94.hex_c9.Thm_PaperI_Split_kappa_nonneg
public import Theorems.hex_69.hex_d4.Thm_PaperI_Split_w1_nonneg
public import Theorems.hex_e4.hex_c7.Thm_PaperI_Split_cliqueEdge_load_eq
public import Theorems.hex_51.hex_80.Thm_PaperI_Split_crossEdge_load_le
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
theorem _root_.solution (w2 : CliqueTri G → ℝ) (h2 : ResidualPacking G w2) :
    FeasiblePacking G (wcom G w2) := by
  refine ⟨?_, ?_⟩
  · intro T
    cases T with
    | inl t => exact h2.1 t
    | inr T => exact w1_nonneg G (Sum.inr T)
  · intro e
    cases e with
    | inl e =>
      have hsplit :
          (∑ T ∈ Finset.univ.filter (fun T => edgeMem G (Sum.inl e) T), wcom G w2 T)
            = (∑ t ∈ Finset.univ.filter
                  (fun t => edgeMem G (Sum.inl e) (Sum.inl t)), w2 t)
              + (∑ b ∈ Finset.univ.filter
                  (fun b => edgeMem G (Sum.inl e) (Sum.inr b)), w1 G (Sum.inr b)) := by
        simp only [Finset.sum_filter, Fintype.sum_sum_type, wcom]
      have hfull :
          (∑ T ∈ Finset.univ.filter (fun T => edgeMem G (Sum.inl e) T), w1 G T)
            = (∑ b ∈ Finset.univ.filter
                  (fun b => edgeMem G (Sum.inl e) (Sum.inr b)), w1 G (Sum.inr b)) := by
        simp only [Finset.sum_filter, Fintype.sum_sum_type, w1, ite_self,
          Finset.sum_const_zero, zero_add]
      have hmix :
          (∑ b ∈ Finset.univ.filter
              (fun b => edgeMem G (Sum.inl e) (Sum.inr b)), w1 G (Sum.inr b))
            = min (kappa G e) 1 := hfull.symm.trans (cliqueEdge_load_eq G e)
      have hkey : min (kappa G e) 1 + max (1 - kappa G e) 0 = 1 := by
        have hk := kappa_nonneg G e
        rcases le_total (kappa G e) 1 with h | h
        · rw [min_eq_left h, max_eq_left (by linarith)]; ring
        · rw [min_eq_right h, max_eq_right (by linarith)]; ring
      have h22 := h2.2 e
      have hres : residual G e = max (1 - kappa G e) 0 := rfl
      rw [hres] at h22
      rw [hsplit, hmix]
      linarith [hkey, h22]
    | inr e =>
      have hcongr :
          (∑ T ∈ Finset.univ.filter (fun T => edgeMem G (Sum.inr e) T), wcom G w2 T)
            = ∑ T ∈ Finset.univ.filter (fun T => edgeMem G (Sum.inr e) T), w1 G T := by
        apply Finset.sum_congr rfl
        intro T hT
        rw [Finset.mem_filter] at hT
        cases T with
        | inl a => exact absurd hT.2 (by simp [edgeMem])
        | inr b => rfl
      rw [hcongr]
      exact crossEdge_load_le G e
end PaperI.Split
