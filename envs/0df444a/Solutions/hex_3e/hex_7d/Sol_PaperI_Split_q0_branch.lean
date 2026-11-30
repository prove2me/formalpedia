-- Prove2me | solution 1 for PaperI.Split.q0_branch
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:57:51.815995+00:00
-- url     : https://prove2.me/submissions/79fe4537-340c-466a-8515-ece4573a3db2

module
public import Mathlib
public import Definitions.hex_a5.hex_42.Def_ErdosPaperI_FiniteLPDuality
public import Definitions.hex_7e.hex_b7.Def_ErdosPaperI_Statement
public import Theorems.hex_5a.hex_02.Thm_PaperI_Split_residualCover_one
public import Theorems.hex_4c.hex_26.Thm_PaperI_Split_choose3_cast_real
public import Theorems.hex_44.hex_bd.Thm_PaperI_Split_kappa_eq_zero_of_q_zero
public import Theorems.hex_d6.hex_6e.Thm_PaperI_Split_cover_double_count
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
theorem _root_.solution (hq : G.q = 0) :
    (Rq (G.p : ℚ) 0 : ℝ) - (G.p : ℝ) / 2 ≤ G.Mcov := by
  have hk : ∀ e, kappa G e = 0 := kappa_eq_zero_of_q_zero G hq
  have hRq : (Rq (G.p : ℚ) 0 : ℝ) = (G.p : ℝ) ^ 2 / 6 := by
    simp only [Rq]; push_cast; ring
  unfold Split.Mcov Split.McovObj
  apply le_csInf
  · exact ⟨∑ e, (1 - kappa G e) * (1 : ℝ), fun _ => (1 : ℝ), residualCover_one G, by simp⟩
  · rintro v ⟨z, hz, rfl⟩
    have hz1 : ∀ e, 0 ≤ z e := fun e => (hz.1 e).1
    have hsum : ∑ e, (1 - kappa G e) * z e = ∑ e, z e := by
      refine Finset.sum_congr rfl (fun e _ => ?_); rw [hk e]; ring
    rw [hsum]
    have hp0 : (0 : ℝ) ≤ (G.p : ℝ) := by positivity
    rcases Nat.lt_or_ge G.p 3 with hp | hp
    · have hnn : 0 ≤ ∑ e, z e := Finset.sum_nonneg (fun e _ => hz1 e)
      have hple : (G.p : ℝ) ≤ 2 := by exact_mod_cast (show G.p ≤ 2 by omega)
      rw [hRq]; nlinarith
    · have hdc := cover_double_count G hp hz
      have hC3 : (Nat.choose G.p 3 : ℝ)
          = (G.p : ℝ) * ((G.p : ℝ) - 1) * ((G.p : ℝ) - 2) / 6 :=
        choose3_cast_real (by omega)
      have hp2 : (0 : ℝ) < (G.p : ℝ) - 2 := by
        have : (3 : ℝ) ≤ (G.p : ℝ) := by exact_mod_cast hp
        linarith
      rw [hRq]
      rw [hC3] at hdc
      nlinarith [hdc, hp2, mul_nonneg hp0 (le_of_lt hp2)]
end PaperI.Split
