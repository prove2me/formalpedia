-- Prove2me | solution 1 for ProperEqExtensive.Sec3.lemma_3_4_fails_at_one
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:21:47.269694+00:00
-- url     : https://prove2.me/submissions/4580dc4b-81fa-4a7e-b4a4-cf395a591a09

import Mathlib
import Definitions.hex_c3.hex_60.Def_ProperEqExtensive_Poly

namespace ProperEqExtensive.Sec3

open ProperEqExtensive

private lemma mem_partX_one (v : Fin 2 → ℝ) :
    v ∈ partX (fun _ : Fin 1 => (1 : ℤ)) ↔
      0 ≤ v 0 ∧ v 0 ≤ 1 ∧ |v 1| ≤ 1 - v 0 ∧ v 1 ≤ 1 - v 0 := by
  unfold partX wz
  simp [Fin.forall_fin_one]

theorem lemma_3_4_fails_at_one' :
    ∃ (w : Fin 1 → ℤ) (s s' : Fin 2 → ℝ),
      s ∈ Set.extremePoints ℝ (partX w) ∧ s' ∈ Set.extremePoints ℝ (partX w) ∧
      partUtilde w s' < partUtilde w s ∧ partU w s 1 = partU w s' 1 := by
  refine ⟨fun _ => 1, ![1, 0], ![0, -1], ?_, ?_, ?_, ?_⟩
  · rw [mem_extremePoints]
    refine ⟨(mem_partX_one _).2 (by simp), ?_⟩
    intro x1 hx1 x2 hx2 hseg
    rw [mem_partX_one] at hx1 hx2
    obtain ⟨a, b, ha, hb, hab, hx⟩ := hseg
    have e0 := congrFun hx 0
    have e1 := congrFun hx 1
    simp at e0 e1
    have t1 : x1 0 = 1 := by nlinarith
    have t2 : x2 0 = 1 := by nlinarith
    have z1 : x1 1 = 0 := by
      have := hx1.2.2.1; rw [t1] at this; simp at this; exact this
    have z2 : x2 1 = 0 := by
      have := hx2.2.2.1; rw [t2] at this; simp at this; exact this
    refine ⟨?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp [t1, t2, z1, z2]
  · rw [mem_extremePoints]
    refine ⟨(mem_partX_one _).2 (by norm_num), ?_⟩
    intro x1 hx1 x2 hx2 hseg
    rw [mem_partX_one] at hx1 hx2
    obtain ⟨a, b, ha, hb, hab, hx⟩ := hseg
    have e0 := congrFun hx 0
    have e1 := congrFun hx 1
    simp at e0 e1
    have t1 : x1 0 = 0 := by nlinarith
    have t2 : x2 0 = 0 := by nlinarith
    have l1 : -1 ≤ x1 1 := by have := hx1.2.2.1; rw [t1] at this; linarith [neg_abs_le (x1 1)]
    have l2 : -1 ≤ x2 1 := by have := hx2.2.2.1; rw [t2] at this; linarith [neg_abs_le (x2 1)]
    have z1 : x1 1 = -1 := by nlinarith
    have z2 : x2 1 = -1 := by nlinarith
    refine ⟨?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp [t1, t2, z1, z2]
  · unfold partUtilde wz; simp; norm_num
  · unfold partU partUtilde partDelta wz wnorm1; simp; norm_num

end ProperEqExtensive.Sec3

open ProperEqExtensive in
theorem solution :
    ∃ (w : Fin 1 → ℤ) (s s' : Fin 2 → ℝ),
      s ∈ Set.extremePoints ℝ (partX w) ∧ s' ∈ Set.extremePoints ℝ (partX w) ∧
      partUtilde w s' < partUtilde w s ∧ partU w s 1 = partU w s' 1 :=
  ProperEqExtensive.Sec3.lemma_3_4_fails_at_one'
