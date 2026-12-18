-- Prove2me | solution 1 for ChoresWMMS.lemma_3_domination
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T12:27:44.609114+00:00
-- url     : https://prove2.me/submissions/6a1fbeec-4ce0-4552-96ad-6193e8abc31d

import Theorems.hex_24.hex_07.Thm_ChoresWMMS_lemma_3_tables_4_5

namespace ChoresWMMS
namespace DOM

theorem r11 (α t : ℝ) (hα0 : 0 < α) (ht : 0 < t) :
    max ((lemma3I1 α t).cost 0 (bundle (![1, 1, 1] : Fin 3 → Fin 2) 0) / (lemma3I1 α t).w 0) ((lemma3I1 α t).cost 1 (bundle (![1, 1, 1] : Fin 3 → Fin 2) 1) / (lemma3I1 α t).w 1) = max (0) (α + 1) := by
  obtain ⟨a, b⟩ := (lemma_3_tables_4_5 α t).1.1
  have hw0 : (lemma3I1 α t).w 0 = α * t := rfl
  have hw1 : (lemma3I1 α t).w 1 = t := rfl
  rw [a, b, hw0, hw1]; congr 1 <;> field_simp <;> ring

theorem r21 (α t : ℝ) (hα0 : 0 < α) (ht : 0 < t) :
    max ((lemma3I2 α t).cost 0 (bundle (![1, 1, 1] : Fin 3 → Fin 2) 0) / (lemma3I2 α t).w 0) ((lemma3I2 α t).cost 1 (bundle (![1, 1, 1] : Fin 3 → Fin 2) 1) / (lemma3I2 α t).w 1) = max (0) (α + 1) := by
  obtain ⟨a, b⟩ := (lemma_3_tables_4_5 α t).2.1
  have hw0 : (lemma3I2 α t).w 0 = α * t := rfl
  have hw1 : (lemma3I2 α t).w 1 = t := rfl
  rw [a, b, hw0, hw1]; congr 1 <;> field_simp <;> ring

theorem r12 (α t : ℝ) (hα0 : 0 < α) (ht : 0 < t) :
    max ((lemma3I1 α t).cost 0 (bundle (![1, 1, 0] : Fin 3 → Fin 2) 0) / (lemma3I1 α t).w 0) ((lemma3I1 α t).cost 1 (bundle (![1, 1, 0] : Fin 3 → Fin 2) 1) / (lemma3I1 α t).w 1) = max (1 / (2 * α)) (α / 2 + 3 / 2) := by
  obtain ⟨a, b⟩ := (lemma_3_tables_4_5 α t).1.2.1
  have hw0 : (lemma3I1 α t).w 0 = α * t := rfl
  have hw1 : (lemma3I1 α t).w 1 = t := rfl
  rw [a, b, hw0, hw1]; congr 1 <;> field_simp <;> ring

theorem r22 (α t : ℝ) (hα0 : 0 < α) (ht : 0 < t) :
    max ((lemma3I2 α t).cost 0 (bundle (![1, 1, 0] : Fin 3 → Fin 2) 0) / (lemma3I2 α t).w 0) ((lemma3I2 α t).cost 1 (bundle (![1, 1, 0] : Fin 3 → Fin 2) 1) / (lemma3I2 α t).w 1) = max (1 / α) (α / 2 + 1) := by
  obtain ⟨a, b⟩ := (lemma_3_tables_4_5 α t).2.2.1
  have hw0 : (lemma3I2 α t).w 0 = α * t := rfl
  have hw1 : (lemma3I2 α t).w 1 = t := rfl
  rw [a, b, hw0, hw1]; congr 1 <;> field_simp <;> ring

theorem r13 (α t : ℝ) (hα0 : 0 < α) (ht : 0 < t) :
    max ((lemma3I1 α t).cost 0 (bundle (![1, 0, 1] : Fin 3 → Fin 2) 0) / (lemma3I1 α t).w 0) ((lemma3I1 α t).cost 1 (bundle (![1, 0, 1] : Fin 3 → Fin 2) 1) / (lemma3I1 α t).w 1) = max (1 / (2 * α)) (α) := by
  obtain ⟨a, b⟩ := (lemma_3_tables_4_5 α t).1.2.2.1
  have hw0 : (lemma3I1 α t).w 0 = α * t := rfl
  have hw1 : (lemma3I1 α t).w 1 = t := rfl
  rw [a, b, hw0, hw1]; congr 1 <;> field_simp <;> ring

theorem r23 (α t : ℝ) (hα0 : 0 < α) (ht : 0 < t) :
    max ((lemma3I2 α t).cost 0 (bundle (![1, 0, 1] : Fin 3 → Fin 2) 0) / (lemma3I2 α t).w 0) ((lemma3I2 α t).cost 1 (bundle (![1, 0, 1] : Fin 3 → Fin 2) 1) / (lemma3I2 α t).w 1) = max (0) (α) := by
  obtain ⟨a, b⟩ := (lemma_3_tables_4_5 α t).2.2.2.1
  have hw0 : (lemma3I2 α t).w 0 = α * t := rfl
  have hw1 : (lemma3I2 α t).w 1 = t := rfl
  rw [a, b, hw0, hw1]; congr 1 <;> field_simp <;> ring

theorem r14 (α t : ℝ) (hα0 : 0 < α) (ht : 0 < t) :
    max ((lemma3I1 α t).cost 0 (bundle (![1, 0, 0] : Fin 3 → Fin 2) 0) / (lemma3I1 α t).w 0) ((lemma3I1 α t).cost 1 (bundle (![1, 0, 0] : Fin 3 → Fin 2) 1) / (lemma3I1 α t).w 1) = max (1 / α) (α / 2 + 1 / 2) := by
  obtain ⟨a, b⟩ := (lemma_3_tables_4_5 α t).1.2.2.2.1
  have hw0 : (lemma3I1 α t).w 0 = α * t := rfl
  have hw1 : (lemma3I1 α t).w 1 = t := rfl
  rw [a, b, hw0, hw1]; congr 1 <;> field_simp <;> ring

theorem r24 (α t : ℝ) (hα0 : 0 < α) (ht : 0 < t) :
    max ((lemma3I2 α t).cost 0 (bundle (![1, 0, 0] : Fin 3 → Fin 2) 0) / (lemma3I2 α t).w 0) ((lemma3I2 α t).cost 1 (bundle (![1, 0, 0] : Fin 3 → Fin 2) 1) / (lemma3I2 α t).w 1) = max (1 / α) (α / 2) := by
  obtain ⟨a, b⟩ := (lemma_3_tables_4_5 α t).2.2.2.2.1
  have hw0 : (lemma3I2 α t).w 0 = α * t := rfl
  have hw1 : (lemma3I2 α t).w 1 = t := rfl
  rw [a, b, hw0, hw1]; congr 1 <;> field_simp <;> ring

theorem r15 (α t : ℝ) (hα0 : 0 < α) (ht : 0 < t) :
    max ((lemma3I1 α t).cost 0 (bundle (![0, 1, 1] : Fin 3 → Fin 2) 0) / (lemma3I1 α t).w 0) ((lemma3I1 α t).cost 1 (bundle (![0, 1, 1] : Fin 3 → Fin 2) 1) / (lemma3I1 α t).w 1) = max (1) (α / 2 + 1 / 2) := by
  obtain ⟨a, b⟩ := (lemma_3_tables_4_5 α t).1.2.2.2.2.1
  have hw0 : (lemma3I1 α t).w 0 = α * t := rfl
  have hw1 : (lemma3I1 α t).w 1 = t := rfl
  rw [a, b, hw0, hw1]; congr 1 <;> field_simp <;> ring

theorem r25 (α t : ℝ) (hα0 : 0 < α) (ht : 0 < t) :
    max ((lemma3I2 α t).cost 0 (bundle (![0, 1, 1] : Fin 3 → Fin 2) 0) / (lemma3I2 α t).w 0) ((lemma3I2 α t).cost 1 (bundle (![0, 1, 1] : Fin 3 → Fin 2) 1) / (lemma3I2 α t).w 1) = max (1) (α / 2 + 1) := by
  obtain ⟨a, b⟩ := (lemma_3_tables_4_5 α t).2.2.2.2.2.1
  have hw0 : (lemma3I2 α t).w 0 = α * t := rfl
  have hw1 : (lemma3I2 α t).w 1 = t := rfl
  rw [a, b, hw0, hw1]; congr 1 <;> field_simp <;> ring

theorem r16 (α t : ℝ) (hα0 : 0 < α) (ht : 0 < t) :
    max ((lemma3I1 α t).cost 0 (bundle (![0, 1, 0] : Fin 3 → Fin 2) 0) / (lemma3I1 α t).w 0) ((lemma3I1 α t).cost 1 (bundle (![0, 1, 0] : Fin 3 → Fin 2) 1) / (lemma3I1 α t).w 1) = max (1 + 1 / (2 * α)) (1) := by
  obtain ⟨a, b⟩ := (lemma_3_tables_4_5 α t).1.2.2.2.2.2.1
  have hw0 : (lemma3I1 α t).w 0 = α * t := rfl
  have hw1 : (lemma3I1 α t).w 1 = t := rfl
  rw [a, b, hw0, hw1]; congr 1 <;> field_simp <;> ring

theorem r26 (α t : ℝ) (hα0 : 0 < α) (ht : 0 < t) :
    max ((lemma3I2 α t).cost 0 (bundle (![0, 1, 0] : Fin 3 → Fin 2) 0) / (lemma3I2 α t).w 0) ((lemma3I2 α t).cost 1 (bundle (![0, 1, 0] : Fin 3 → Fin 2) 1) / (lemma3I2 α t).w 1) = max (1 + 1 / α) (1) := by
  obtain ⟨a, b⟩ := (lemma_3_tables_4_5 α t).2.2.2.2.2.2.1
  have hw0 : (lemma3I2 α t).w 0 = α * t := rfl
  have hw1 : (lemma3I2 α t).w 1 = t := rfl
  rw [a, b, hw0, hw1]; congr 1 <;> field_simp <;> ring

theorem r17 (α t : ℝ) (hα0 : 0 < α) (ht : 0 < t) :
    max ((lemma3I1 α t).cost 0 (bundle (![0, 0, 1] : Fin 3 → Fin 2) 0) / (lemma3I1 α t).w 0) ((lemma3I1 α t).cost 1 (bundle (![0, 0, 1] : Fin 3 → Fin 2) 1) / (lemma3I1 α t).w 1) = max (1 + 1 / (2 * α)) (α / 2 - 1 / 2) := by
  obtain ⟨a, b⟩ := (lemma_3_tables_4_5 α t).1.2.2.2.2.2.2.1
  have hw0 : (lemma3I1 α t).w 0 = α * t := rfl
  have hw1 : (lemma3I1 α t).w 1 = t := rfl
  rw [a, b, hw0, hw1]; congr 1 <;> field_simp <;> ring

theorem r27 (α t : ℝ) (hα0 : 0 < α) (ht : 0 < t) :
    max ((lemma3I2 α t).cost 0 (bundle (![0, 0, 1] : Fin 3 → Fin 2) 0) / (lemma3I2 α t).w 0) ((lemma3I2 α t).cost 1 (bundle (![0, 0, 1] : Fin 3 → Fin 2) 1) / (lemma3I2 α t).w 1) = max (1) (α / 2) := by
  obtain ⟨a, b⟩ := (lemma_3_tables_4_5 α t).2.2.2.2.2.2.2.1
  have hw0 : (lemma3I2 α t).w 0 = α * t := rfl
  have hw1 : (lemma3I2 α t).w 1 = t := rfl
  rw [a, b, hw0, hw1]; congr 1 <;> field_simp <;> ring

theorem r18 (α t : ℝ) (hα0 : 0 < α) (ht : 0 < t) :
    max ((lemma3I1 α t).cost 0 (bundle (![0, 0, 0] : Fin 3 → Fin 2) 0) / (lemma3I1 α t).w 0) ((lemma3I1 α t).cost 1 (bundle (![0, 0, 0] : Fin 3 → Fin 2) 1) / (lemma3I1 α t).w 1) = max (1 + 1 / α) (0) := by
  obtain ⟨a, b⟩ := (lemma_3_tables_4_5 α t).1.2.2.2.2.2.2.2
  have hw0 : (lemma3I1 α t).w 0 = α * t := rfl
  have hw1 : (lemma3I1 α t).w 1 = t := rfl
  rw [a, b, hw0, hw1]; congr 1 <;> field_simp <;> ring

theorem r28 (α t : ℝ) (hα0 : 0 < α) (ht : 0 < t) :
    max ((lemma3I2 α t).cost 0 (bundle (![0, 0, 0] : Fin 3 → Fin 2) 0) / (lemma3I2 α t).w 0) ((lemma3I2 α t).cost 1 (bundle (![0, 0, 0] : Fin 3 → Fin 2) 1) / (lemma3I2 α t).w 1) = max (1 + 1 / α) (0) := by
  obtain ⟨a, b⟩ := (lemma_3_tables_4_5 α t).2.2.2.2.2.2.2.2
  have hw0 : (lemma3I2 α t).w 0 = α * t := rfl
  have hw1 : (lemma3I2 α t).w 1 = t := rfl
  rw [a, b, hw0, hw1]; congr 1 <;> field_simp <;> ring

theorem phi_lt (α : ℝ) (hα : 1 ≤ α) (hφ : α < (Real.sqrt 5 + 1) / 2) :
    α / 2 + 1 / 2 ≤ 1 + 1 / (2 * α) := by
  have h := (Real.lt_sqrt (by linarith : (0:ℝ) ≤ 2 * α - 1)).mp (by linarith)
  rw [show 1 + 1 / (2 * α) = (2 * α + 1) / (2 * α) by field_simp, le_div_iff₀ (by linarith)]
  nlinarith

theorem phi_ge (α : ℝ) (hα : 1 ≤ α) (hφ : ¬ α < (Real.sqrt 5 + 1) / 2) :
    1 + 1 / (2 * α) ≤ α / 2 + 1 / 2 := by
  push Not at hφ
  have h5 : Real.sqrt 5 ≤ 2 * α - 1 := by linarith
  have h7 : 5 ≤ (2 * α - 1) ^ 2 := by
    have := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
    nlinarith [mul_self_le_mul_self (Real.sqrt_nonneg 5) h5]
  rw [show 1 + 1 / (2 * α) = (2 * α + 1) / (2 * α) by field_simp, div_le_iff₀ (by linarith)]
  nlinarith

theorem s3_le (α : ℝ) (hα : 1 ≤ α) (hs3 : α ≤ Real.sqrt 3 + 1) : α / 2 ≤ 1 + 1 / α := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hd : α - 1 ≤ Real.sqrt 3 := by linarith
  have : (α - 1) ^ 2 ≤ 3 := by nlinarith [mul_self_le_mul_self (by linarith : (0:ℝ) ≤ α - 1) hd]
  rw [show 1 + 1 / α = (α + 1) / α by field_simp, le_div_iff₀ (by linarith)]
  nlinarith

theorem s3_gt (α : ℝ) (hα : 1 ≤ α) (hs3 : ¬ α ≤ Real.sqrt 3 + 1) : 1 + 1 / α ≤ α / 2 := by
  push Not at hs3
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hd : Real.sqrt 3 ≤ α - 1 := by linarith
  have : 3 ≤ (α - 1) ^ 2 := by nlinarith [mul_self_le_mul_self (Real.sqrt_nonneg 3) hd]
  rw [show 1 + 1 / α = (α + 1) / α by field_simp, div_le_iff₀ (by linarith)]
  nlinarith

theorem three_of (α : ℝ) (hs : α ≤ Real.sqrt 2 + 1) : α ≤ 3 := by
  have : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

theorem two_of (α : ℝ) (hs : Real.sqrt 2 + 1 < α) : 2 ≤ α := by
  have : 1 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

end DOM
end ChoresWMMS

open ChoresWMMS ChoresWMMS.DOM in
theorem solution (α t : ℝ) (hα : 1 ≤ α) (ht : 0 < t) :
    (α ≤ Real.sqrt 2 + 1 →
      max ((lemma3I1 α t).cost 0 (bundle (![0, 1, 0] : Fin 3 → Fin 2) 0) / (lemma3I1 α t).w 0) ((lemma3I1 α t).cost 1 (bundle (![0, 1, 0] : Fin 3 → Fin 2) 1) / (lemma3I1 α t).w 1) ≤ max ((lemma3I1 α t).cost 0 (bundle (![0, 0, 0] : Fin 3 → Fin 2) 0) / (lemma3I1 α t).w 0) ((lemma3I1 α t).cost 1 (bundle (![0, 0, 0] : Fin 3 → Fin 2) 1) / (lemma3I1 α t).w 1) ∧
      max ((lemma3I1 α t).cost 0 (bundle (![0, 0, 1] : Fin 3 → Fin 2) 0) / (lemma3I1 α t).w 0) ((lemma3I1 α t).cost 1 (bundle (![0, 0, 1] : Fin 3 → Fin 2) 1) / (lemma3I1 α t).w 1) ≤ max ((lemma3I1 α t).cost 0 (bundle (![0, 0, 0] : Fin 3 → Fin 2) 0) / (lemma3I1 α t).w 0) ((lemma3I1 α t).cost 1 (bundle (![0, 0, 0] : Fin 3 → Fin 2) 1) / (lemma3I1 α t).w 1) ∧
      max ((lemma3I1 α t).cost 0 (bundle (![1, 0, 0] : Fin 3 → Fin 2) 0) / (lemma3I1 α t).w 0) ((lemma3I1 α t).cost 1 (bundle (![1, 0, 0] : Fin 3 → Fin 2) 1) / (lemma3I1 α t).w 1) ≤ max ((lemma3I1 α t).cost 0 (bundle (![1, 1, 1] : Fin 3 → Fin 2) 0) / (lemma3I1 α t).w 0) ((lemma3I1 α t).cost 1 (bundle (![1, 1, 1] : Fin 3 → Fin 2) 1) / (lemma3I1 α t).w 1) ∧
      max ((lemma3I1 α t).cost 0 (bundle (![1, 0, 0] : Fin 3 → Fin 2) 0) / (lemma3I1 α t).w 0) ((lemma3I1 α t).cost 1 (bundle (![1, 0, 0] : Fin 3 → Fin 2) 1) / (lemma3I1 α t).w 1) ≤ max ((lemma3I1 α t).cost 0 (bundle (![1, 1, 0] : Fin 3 → Fin 2) 0) / (lemma3I1 α t).w 0) ((lemma3I1 α t).cost 1 (bundle (![1, 1, 0] : Fin 3 → Fin 2) 1) / (lemma3I1 α t).w 1) ∧
      max ((lemma3I1 α t).cost 0 (bundle (![1, 0, 0] : Fin 3 → Fin 2) 0) / (lemma3I1 α t).w 0) ((lemma3I1 α t).cost 1 (bundle (![1, 0, 0] : Fin 3 → Fin 2) 1) / (lemma3I1 α t).w 1) ≤ max ((lemma3I1 α t).cost 0 (bundle (![1, 0, 1] : Fin 3 → Fin 2) 0) / (lemma3I1 α t).w 0) ((lemma3I1 α t).cost 1 (bundle (![1, 0, 1] : Fin 3 → Fin 2) 1) / (lemma3I1 α t).w 1) ∧
      max ((lemma3I1 α t).cost 0 (bundle (![0, 1, 1] : Fin 3 → Fin 2) 0) / (lemma3I1 α t).w 0) ((lemma3I1 α t).cost 1 (bundle (![0, 1, 1] : Fin 3 → Fin 2) 1) / (lemma3I1 α t).w 1) ≤ max ((lemma3I1 α t).cost 0 (bundle (![1, 1, 1] : Fin 3 → Fin 2) 0) / (lemma3I1 α t).w 0) ((lemma3I1 α t).cost 1 (bundle (![1, 1, 1] : Fin 3 → Fin 2) 1) / (lemma3I1 α t).w 1) ∧
      max ((lemma3I1 α t).cost 0 (bundle (![0, 1, 1] : Fin 3 → Fin 2) 0) / (lemma3I1 α t).w 0) ((lemma3I1 α t).cost 1 (bundle (![0, 1, 1] : Fin 3 → Fin 2) 1) / (lemma3I1 α t).w 1) ≤ max ((lemma3I1 α t).cost 0 (bundle (![1, 1, 0] : Fin 3 → Fin 2) 0) / (lemma3I1 α t).w 0) ((lemma3I1 α t).cost 1 (bundle (![1, 1, 0] : Fin 3 → Fin 2) 1) / (lemma3I1 α t).w 1) ∧
      max ((lemma3I1 α t).cost 0 (bundle (![0, 1, 1] : Fin 3 → Fin 2) 0) / (lemma3I1 α t).w 0) ((lemma3I1 α t).cost 1 (bundle (![0, 1, 1] : Fin 3 → Fin 2) 1) / (lemma3I1 α t).w 1) ≤ max ((lemma3I1 α t).cost 0 (bundle (![1, 0, 1] : Fin 3 → Fin 2) 0) / (lemma3I1 α t).w 0) ((lemma3I1 α t).cost 1 (bundle (![1, 0, 1] : Fin 3 → Fin 2) 1) / (lemma3I1 α t).w 1) ∧
      min (max ((lemma3I1 α t).cost 0 (bundle (![1, 0, 0] : Fin 3 → Fin 2) 0) / (lemma3I1 α t).w 0) ((lemma3I1 α t).cost 1 (bundle (![1, 0, 0] : Fin 3 → Fin 2) 1) / (lemma3I1 α t).w 1)) (max ((lemma3I1 α t).cost 0 (bundle (![0, 1, 0] : Fin 3 → Fin 2) 0) / (lemma3I1 α t).w 0) ((lemma3I1 α t).cost 1 (bundle (![0, 1, 0] : Fin 3 → Fin 2) 1) / (lemma3I1 α t).w 1)) = min (1 + 1 / (2 * α)) (1 / 2 + α / 2) ∧
      min (max ((lemma3I1 α t).cost 0 (bundle (![1, 0, 0] : Fin 3 → Fin 2) 0) / (lemma3I1 α t).w 0) ((lemma3I1 α t).cost 1 (bundle (![1, 0, 0] : Fin 3 → Fin 2) 1) / (lemma3I1 α t).w 1)) (max ((lemma3I1 α t).cost 0 (bundle (![0, 1, 0] : Fin 3 → Fin 2) 0) / (lemma3I1 α t).w 0) ((lemma3I1 α t).cost 1 (bundle (![0, 1, 0] : Fin 3 → Fin 2) 1) / (lemma3I1 α t).w 1)) = (if α < (Real.sqrt 5 + 1) / 2 then 1 / 2 + α / 2 else 1 + 1 / (2 * α))) ∧
    (Real.sqrt 2 + 1 < α →
      max ((lemma3I2 α t).cost 0 (bundle (![1, 0, 0] : Fin 3 → Fin 2) 0) / (lemma3I2 α t).w 0) ((lemma3I2 α t).cost 1 (bundle (![1, 0, 0] : Fin 3 → Fin 2) 1) / (lemma3I2 α t).w 1) ≤ max ((lemma3I2 α t).cost 0 (bundle (![1, 1, 1] : Fin 3 → Fin 2) 0) / (lemma3I2 α t).w 0) ((lemma3I2 α t).cost 1 (bundle (![1, 1, 1] : Fin 3 → Fin 2) 1) / (lemma3I2 α t).w 1) ∧
      max ((lemma3I2 α t).cost 0 (bundle (![1, 0, 0] : Fin 3 → Fin 2) 0) / (lemma3I2 α t).w 0) ((lemma3I2 α t).cost 1 (bundle (![1, 0, 0] : Fin 3 → Fin 2) 1) / (lemma3I2 α t).w 1) ≤ max ((lemma3I2 α t).cost 0 (bundle (![1, 1, 0] : Fin 3 → Fin 2) 0) / (lemma3I2 α t).w 0) ((lemma3I2 α t).cost 1 (bundle (![1, 1, 0] : Fin 3 → Fin 2) 1) / (lemma3I2 α t).w 1) ∧
      max ((lemma3I2 α t).cost 0 (bundle (![1, 0, 0] : Fin 3 → Fin 2) 0) / (lemma3I2 α t).w 0) ((lemma3I2 α t).cost 1 (bundle (![1, 0, 0] : Fin 3 → Fin 2) 1) / (lemma3I2 α t).w 1) ≤ max ((lemma3I2 α t).cost 0 (bundle (![1, 0, 1] : Fin 3 → Fin 2) 0) / (lemma3I2 α t).w 0) ((lemma3I2 α t).cost 1 (bundle (![1, 0, 1] : Fin 3 → Fin 2) 1) / (lemma3I2 α t).w 1) ∧
      max ((lemma3I2 α t).cost 0 (bundle (![1, 0, 0] : Fin 3 → Fin 2) 0) / (lemma3I2 α t).w 0) ((lemma3I2 α t).cost 1 (bundle (![1, 0, 0] : Fin 3 → Fin 2) 1) / (lemma3I2 α t).w 1) ≤ max ((lemma3I2 α t).cost 0 (bundle (![0, 1, 1] : Fin 3 → Fin 2) 0) / (lemma3I2 α t).w 0) ((lemma3I2 α t).cost 1 (bundle (![0, 1, 1] : Fin 3 → Fin 2) 1) / (lemma3I2 α t).w 1) ∧
      max ((lemma3I2 α t).cost 0 (bundle (![0, 0, 1] : Fin 3 → Fin 2) 0) / (lemma3I2 α t).w 0) ((lemma3I2 α t).cost 1 (bundle (![0, 0, 1] : Fin 3 → Fin 2) 1) / (lemma3I2 α t).w 1) ≤ max ((lemma3I2 α t).cost 0 (bundle (![1, 1, 1] : Fin 3 → Fin 2) 0) / (lemma3I2 α t).w 0) ((lemma3I2 α t).cost 1 (bundle (![1, 1, 1] : Fin 3 → Fin 2) 1) / (lemma3I2 α t).w 1) ∧
      max ((lemma3I2 α t).cost 0 (bundle (![0, 0, 1] : Fin 3 → Fin 2) 0) / (lemma3I2 α t).w 0) ((lemma3I2 α t).cost 1 (bundle (![0, 0, 1] : Fin 3 → Fin 2) 1) / (lemma3I2 α t).w 1) ≤ max ((lemma3I2 α t).cost 0 (bundle (![1, 1, 0] : Fin 3 → Fin 2) 0) / (lemma3I2 α t).w 0) ((lemma3I2 α t).cost 1 (bundle (![1, 1, 0] : Fin 3 → Fin 2) 1) / (lemma3I2 α t).w 1) ∧
      max ((lemma3I2 α t).cost 0 (bundle (![0, 0, 1] : Fin 3 → Fin 2) 0) / (lemma3I2 α t).w 0) ((lemma3I2 α t).cost 1 (bundle (![0, 0, 1] : Fin 3 → Fin 2) 1) / (lemma3I2 α t).w 1) ≤ max ((lemma3I2 α t).cost 0 (bundle (![1, 0, 1] : Fin 3 → Fin 2) 0) / (lemma3I2 α t).w 0) ((lemma3I2 α t).cost 1 (bundle (![1, 0, 1] : Fin 3 → Fin 2) 1) / (lemma3I2 α t).w 1) ∧
      max ((lemma3I2 α t).cost 0 (bundle (![0, 0, 1] : Fin 3 → Fin 2) 0) / (lemma3I2 α t).w 0) ((lemma3I2 α t).cost 1 (bundle (![0, 0, 1] : Fin 3 → Fin 2) 1) / (lemma3I2 α t).w 1) ≤ max ((lemma3I2 α t).cost 0 (bundle (![0, 1, 1] : Fin 3 → Fin 2) 0) / (lemma3I2 α t).w 0) ((lemma3I2 α t).cost 1 (bundle (![0, 1, 1] : Fin 3 → Fin 2) 1) / (lemma3I2 α t).w 1) ∧
      min (max ((lemma3I2 α t).cost 0 (bundle (![0, 1, 0] : Fin 3 → Fin 2) 0) / (lemma3I2 α t).w 0) ((lemma3I2 α t).cost 1 (bundle (![0, 1, 0] : Fin 3 → Fin 2) 1) / (lemma3I2 α t).w 1)) (max ((lemma3I2 α t).cost 0 (bundle (![1, 0, 0] : Fin 3 → Fin 2) 0) / (lemma3I2 α t).w 0) ((lemma3I2 α t).cost 1 (bundle (![1, 0, 0] : Fin 3 → Fin 2) 1) / (lemma3I2 α t).w 1)) = min (1 + 1 / α) (α / 2) ∧
      min (max ((lemma3I2 α t).cost 0 (bundle (![0, 1, 0] : Fin 3 → Fin 2) 0) / (lemma3I2 α t).w 0) ((lemma3I2 α t).cost 1 (bundle (![0, 1, 0] : Fin 3 → Fin 2) 1) / (lemma3I2 α t).w 1)) (max ((lemma3I2 α t).cost 0 (bundle (![1, 0, 0] : Fin 3 → Fin 2) 0) / (lemma3I2 α t).w 0) ((lemma3I2 α t).cost 1 (bundle (![1, 0, 0] : Fin 3 → Fin 2) 1) / (lemma3I2 α t).w 1)) = (if α ≤ Real.sqrt 3 + 1 then α / 2 else 1 + 1 / α)) := by
  have hα0 : 0 < α := by linarith
  have hx0 : 0 < 1 / α := by positivity
  have hx1 : 1 / α ≤ 1 := by rw [div_le_one hα0]; exact hα
  have hy0 : 0 < 1 / (2 * α) := by positivity
  have hyx : 1 / (2 * α) ≤ 1 / α := by
    rw [div_le_div_iff₀ (by linarith) hα0]; linarith
  refine ⟨fun hs => ?_, fun hs => ?_⟩
  · have h3 := three_of α hs
    have m4 : max (1 / α) (α / 2 + 1 / 2) = α / 2 + 1 / 2 := max_eq_right (by linarith)
    have m6 : max (1 + 1 / (2 * α)) 1 = 1 + 1 / (2 * α) := max_eq_left (by linarith)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine le_of_eq_of_le (r16 α t hα0 ht) (le_of_le_of_eq ?_ (r18 α t hα0 ht).symm)
      (apply max_le <;> first | (apply le_max_of_le_left; (linarith [hx0, hx1, hy0, hyx])) | (apply le_max_of_le_right; (linarith [hx0, hx1, hy0, hyx])))
    · refine le_of_eq_of_le (r17 α t hα0 ht) (le_of_le_of_eq ?_ (r18 α t hα0 ht).symm)
      (apply max_le <;> first | (apply le_max_of_le_left; (linarith [hx0, hx1, hy0, hyx])) | (apply le_max_of_le_right; (linarith [hx0, hx1, hy0, hyx])))
    · refine le_of_eq_of_le (r14 α t hα0 ht) (le_of_le_of_eq ?_ (r11 α t hα0 ht).symm)
      (apply max_le <;> first | (apply le_max_of_le_left; (linarith [hx0, hx1, hy0, hyx])) | (apply le_max_of_le_right; (linarith [hx0, hx1, hy0, hyx])))
    · refine le_of_eq_of_le (r14 α t hα0 ht) (le_of_le_of_eq ?_ (r12 α t hα0 ht).symm)
      (apply max_le <;> first | (apply le_max_of_le_left; (linarith [hx0, hx1, hy0, hyx])) | (apply le_max_of_le_right; (linarith [hx0, hx1, hy0, hyx])))
    · refine le_of_eq_of_le (r14 α t hα0 ht) (le_of_le_of_eq ?_ (r13 α t hα0 ht).symm)
      (apply max_le <;> first | (apply le_max_of_le_left; (linarith [hx0, hx1, hy0, hyx])) | (apply le_max_of_le_right; (linarith [hx0, hx1, hy0, hyx])))
    · refine le_of_eq_of_le (r15 α t hα0 ht) (le_of_le_of_eq ?_ (r11 α t hα0 ht).symm)
      (apply max_le <;> first | (apply le_max_of_le_left; (linarith [hx0, hx1, hy0, hyx])) | (apply le_max_of_le_right; (linarith [hx0, hx1, hy0, hyx])))
    · refine le_of_eq_of_le (r15 α t hα0 ht) (le_of_le_of_eq ?_ (r12 α t hα0 ht).symm)
      (apply max_le <;> first | (apply le_max_of_le_left; (linarith [hx0, hx1, hy0, hyx])) | (apply le_max_of_le_right; (linarith [hx0, hx1, hy0, hyx])))
    · refine le_of_eq_of_le (r15 α t hα0 ht) (le_of_le_of_eq ?_ (r13 α t hα0 ht).symm)
      (apply max_le <;> first | (apply le_max_of_le_left; (linarith [hx0, hx1, hy0, hyx])) | (apply le_max_of_le_right; (linarith [hx0, hx1, hy0, hyx])))
    · rw [r14 α t hα0 ht, r16 α t hα0 ht, m4, m6, min_comm, add_comm (α / 2)]
    · rw [r14 α t hα0 ht, r16 α t hα0 ht, m4, m6]
      split_ifs with hφ
      · rw [min_eq_left (phi_lt α hα hφ)]; ring
      · exact min_eq_right (phi_ge α hα hφ)
  · have h2 := two_of α hs
    have m4 : max (1 / α) (α / 2) = α / 2 := max_eq_right (by linarith)
    have m6 : max (1 + 1 / α) 1 = 1 + 1 / α := max_eq_left (by linarith)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine le_of_eq_of_le (r24 α t hα0 ht) (le_of_le_of_eq ?_ (r21 α t hα0 ht).symm)
      (apply max_le <;> first | (apply le_max_of_le_left; (linarith [hx0, hx1, hy0, hyx])) | (apply le_max_of_le_right; (linarith [hx0, hx1, hy0, hyx])))
    · refine le_of_eq_of_le (r24 α t hα0 ht) (le_of_le_of_eq ?_ (r22 α t hα0 ht).symm)
      (apply max_le <;> first | (apply le_max_of_le_left; (linarith [hx0, hx1, hy0, hyx])) | (apply le_max_of_le_right; (linarith [hx0, hx1, hy0, hyx])))
    · refine le_of_eq_of_le (r24 α t hα0 ht) (le_of_le_of_eq ?_ (r23 α t hα0 ht).symm)
      (apply max_le <;> first | (apply le_max_of_le_left; (linarith [hx0, hx1, hy0, hyx])) | (apply le_max_of_le_right; (linarith [hx0, hx1, hy0, hyx])))
    · refine le_of_eq_of_le (r24 α t hα0 ht) (le_of_le_of_eq ?_ (r25 α t hα0 ht).symm)
      (apply max_le <;> first | (apply le_max_of_le_left; (linarith [hx0, hx1, hy0, hyx])) | (apply le_max_of_le_right; (linarith [hx0, hx1, hy0, hyx])))
    · refine le_of_eq_of_le (r27 α t hα0 ht) (le_of_le_of_eq ?_ (r21 α t hα0 ht).symm)
      (apply max_le <;> first | (apply le_max_of_le_left; (linarith [hx0, hx1, hy0, hyx])) | (apply le_max_of_le_right; (linarith [hx0, hx1, hy0, hyx])))
    · refine le_of_eq_of_le (r27 α t hα0 ht) (le_of_le_of_eq ?_ (r22 α t hα0 ht).symm)
      (apply max_le <;> first | (apply le_max_of_le_left; (linarith [hx0, hx1, hy0, hyx])) | (apply le_max_of_le_right; (linarith [hx0, hx1, hy0, hyx])))
    · refine le_of_eq_of_le (r27 α t hα0 ht) (le_of_le_of_eq ?_ (r23 α t hα0 ht).symm)
      (apply max_le <;> first | (apply le_max_of_le_left; (linarith [hx0, hx1, hy0, hyx])) | (apply le_max_of_le_right; (linarith [hx0, hx1, hy0, hyx])))
    · refine le_of_eq_of_le (r27 α t hα0 ht) (le_of_le_of_eq ?_ (r25 α t hα0 ht).symm)
      (apply max_le <;> first | (apply le_max_of_le_left; (linarith [hx0, hx1, hy0, hyx])) | (apply le_max_of_le_right; (linarith [hx0, hx1, hy0, hyx])))
    · rw [r24 α t hα0 ht, r26 α t hα0 ht, m4, m6]
    · rw [r24 α t hα0 ht, r26 α t hα0 ht, m4, m6]
      split_ifs with hs3
      · exact min_eq_right (s3_le α hα hs3)
      · exact min_eq_left (s3_gt α hα hs3)
