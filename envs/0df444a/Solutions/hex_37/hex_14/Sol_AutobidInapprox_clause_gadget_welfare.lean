-- Prove2me | solution 1 for AutobidInapprox.clause_gadget_welfare
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:38:34.97174+00:00
-- url     : https://prove2.me/submissions/492e82c4-ee44-4686-8be2-e1e79b37dab0

import Mathlib
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_36.hex_5c.Def_AutobidInapprox_ClauseGadget
import Theorems.hex_27.hex_d7.Thm_AutobidInapprox_clause_gadget_equilibrium

noncomputable section
open Classical
open AutobidInapprox

namespace CGW

variable (k : ℕ) (ε M : ℝ)

lemma one_ne : (1 : Fin (k + 2)) ≠ 0 := by simp [Fin.ext_iff]

lemma vC0 : (clauseGadget k ε M).val 0 0 = 1 + ε := by simp [clauseGadget]
lemma vC1 : (clauseGadget k ε M).val 0 1 = (1 + ε) / M := by simp [clauseGadget]
lemma vI0 : (clauseGadget k ε M).val 1 0 = 0 := by simp [clauseGadget, one_ne k]
lemma vI1 : (clauseGadget k ε M).val 1 1 = 1 := by simp [clauseGadget, one_ne k]
lemma vL0 (i : Fin (k + 2)) (h0 : i ≠ 0) (h1 : i ≠ 1) :
    (clauseGadget k ε M).val i 0 = 1 / M := by simp [clauseGadget, h0, h1]
lemma vL1 (i : Fin (k + 2)) (h0 : i ≠ 0) (h1 : i ≠ 1) :
    (clauseGadget k ε M).val i 1 = 0 := by simp [clauseGadget, h0, h1]

lemma sum01 (f : Fin (k + 2) → ℝ) (hf : ∀ i, i ≠ 0 → i ≠ 1 → f i = 0) :
    ∑ i, f i = f 0 + f 1 := by
  rw [Finset.sum_eq_add (0 : Fin (k + 2)) 1 (one_ne k).symm
    (fun c _ hc => hf c hc.1 hc.2) (by simp) (by simp)]

/-- If `x 0 j + x 1 j = 1`, the column sums to at most `1` and entries are nonnegative, the other
entries vanish. -/
lemma rest_zero (z : Fin (k + 2) → ℝ) (hz : ∀ i, 0 ≤ z i) (hs : ∑ i, z i ≤ 1)
    (h01 : z 0 + z 1 = 1) (i : Fin (k + 2)) (h0 : i ≠ 0) (h1 : i ≠ 1) : z i = 0 := by
  have hsub : ({0, 1, i} : Finset (Fin (k + 2))) ⊆ Finset.univ := Finset.subset_univ _
  have := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hz j)
  have hne : (1 : Fin (k + 2)) ≠ i := Ne.symm h1
  have h0' : (0 : Fin (k + 2)) ≠ i := Ne.symm h0
  rw [Finset.sum_insert (by simp [(one_ne k).symm, h0']), Finset.sum_insert (by simp [hne]),
    Finset.sum_singleton] at this
  have := hz i
  linarith

end CGW

theorem solution (k : ℕ) (hk : 1 ≤ k) (ε M : ℝ) (hε : 0 < ε) (hε1 : ε < 1)
    (hM : (1 + ε) / (1 - ε) ≤ M) :
    (clauseGadget k ε M).optAllocWelfare = 2 + ε ∧
    ∃ (m : Fin (k + 2) → ℝ) (x : Fin (k + 2) → Fin 2 → ℝ),
      (clauseGadget k ε M).IsEquilibrium m x ∧ (clauseGadget k ε M).welfare x = 2 ∧
      ∀ (T : ℕ), 1 ≤ T → ∀ α β μ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ μ →
        (clauseGadget k ε M).IsResponsive T α β μ (fun _ => m) (fun _ => x) := by
  set I := clauseGadget k ε M with hI
  have h1me : 0 < 1 - ε := by linarith
  have hMge : 1 + ε ≤ M * (1 - ε) := by rw [div_le_iff₀ h1me] at hM; linarith
  have hMgt : 1 + ε < M := by nlinarith
  have hM0 : 0 < M := by linarith
  have hD : 0 < M - 1 - ε := by linarith
  -- value bounds per item
  have vb0 : ∀ i, I.val i 0 ≤ 1 + ε := by
    intro i
    by_cases h0 : i = 0
    · subst h0; rw [CGW.vC0]
    by_cases h1 : i = 1
    · subst h1; rw [CGW.vI0]; linarith
    rw [CGW.vL0 k ε M i h0 h1, div_le_iff₀ hM0]; nlinarith
  have vb1 : ∀ i, I.val i 1 ≤ 1 := by
    intro i
    by_cases h0 : i = 0
    · subst h0; rw [CGW.vC1, div_le_one hM0]; linarith
    by_cases h1 : i = 1
    · subst h1; rw [CGW.vI1]
    rw [CGW.vL1 k ε M i h0 h1]; linarith
  constructor
  · -- optimal welfare
    have hbd : ∀ z : Fin (k + 2) → Fin 2 → ℝ, IsAllocation z → I.welfare z ≤ 2 + ε := by
      intro z hz
      unfold Instance.welfare
      calc ∑ i, ∑ j, z i j * I.val i j ≤ ∑ i, (z i 0 * (1 + ε) + z i 1 * 1) := by
            apply Finset.sum_le_sum; intro i _
            rw [Fin.sum_univ_two]
            have h0 := mul_le_mul_of_nonneg_left (vb0 i) (hz.1 i 0).1
            have h1 := mul_le_mul_of_nonneg_left (vb1 i) (hz.1 i 1).1
            linarith
        _ = (1 + ε) * ∑ i, z i 0 + ∑ i, z i 1 := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
            congr 1
            · exact Finset.sum_congr rfl (fun i _ => by ring)
            · exact Finset.sum_congr rfl (fun i _ => by ring)
        _ = 2 + ε := by rw [hz.2 0, hz.2 1]; ring
    let z0 : Fin (k + 2) → Fin 2 → ℝ := fun i j => if i = 0 ∧ j = 0 then 1 else
      if i = 1 ∧ j = 1 then 1 else 0
    have hz0 : IsAllocation z0 := by
      refine ⟨fun i j => ?_, fun j => ?_⟩
      · simp only [z0]; split_ifs <;> norm_num
      · rw [CGW.sum01 k (fun i => z0 i j) (fun i h0 h1 => by simp [z0, h0, h1])]
        have hj01 : j = 0 ∨ j = 1 := by fin_cases j <;> simp
        rcases hj01 with rfl | rfl <;> simp [z0, CGW.one_ne k]
    have hw0 : I.welfare z0 = 2 + ε := by
      unfold Instance.welfare
      rw [CGW.sum01 k (fun i => ∑ j, z0 i j * I.val i j) (fun i h0 h1 => by simp [z0, h0, h1])]
      simp only [Fin.sum_univ_two]
      simp only [z0, CGW.one_ne k, Ne.symm (CGW.one_ne k)]
      simp only [and_self, if_true, and_false, if_false, true_and, false_and]
      rw [CGW.vC0, CGW.vI1]
      have : (1 : Fin 2) ≠ 0 := by decide
      simp [this]; ring
    apply le_antisymm
    · refine csSup_le ⟨I.welfare z0, z0, hz0, rfl⟩ ?_
      rintro w ⟨z, hz, rfl⟩; exact hbd z hz
    · apply le_csSup ⟨2 + ε, by rintro w ⟨z, hz, rfl⟩; exact hbd z hz⟩
      exact ⟨z0, hz0, hw0.symm⟩
  · obtain ⟨m, x, heq, hx00, hx01, hx11, hresp⟩ := clause_gadget_equilibrium k hk ε M hε hε1 hM
    refine ⟨m, x, heq, ?_, hresp⟩
    have hx0 : ∀ i j, 0 ≤ x i j := fun i j => (heq.2.1 i j).1
    have hcol : ∀ j, ∑ i, x i j ≤ 1 := fun j => (heq.2.2.2.1 j).1
    have hx10 : x 1 0 = 0 := by
      have hsub2 : ({0, 1} : Finset (Fin (k + 2))) ⊆ Finset.univ := Finset.subset_univ _
      have hpair := Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun j _ _ => hx0 j 0)
      rw [Finset.sum_pair (CGW.one_ne k).symm] at hpair
      have := hcol 0
      have := hx0 1 0
      linarith
    have hrest : ∀ j, x 0 j + x 1 j = 1 → ∀ i, i ≠ 0 → i ≠ 1 → x i j = 0 := by
      intro j h01 i h0 h1
      exact CGW.rest_zero k (fun i => x i j) (fun i => hx0 i j) (hcol j) h01 i h0 h1
    have h0sum : x 0 0 + x 1 0 = 1 := by rw [hx00, hx10]; ring
    have h1sum : x 0 1 + x 1 1 = 1 := by rw [hx01, hx11]; ring
    unfold Instance.welfare
    rw [CGW.sum01 k (fun i => ∑ j, x i j * I.val i j) (fun i h0 h1 => by
      simp only [Fin.sum_univ_two]
      rw [hrest 0 h0sum i h0 h1, hrest 1 h1sum i h0 h1]; ring)]
    simp only [Fin.sum_univ_two]
    rw [hx00, hx01, hx10, hx11, CGW.vC0, CGW.vC1, CGW.vI0, CGW.vI1]
    field_simp
    ring
