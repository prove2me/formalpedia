-- Prove2me | solution 1 for IDPDilation.theorem_21_surrogate_sign_gap
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:40:21.144216+00:00
-- url     : https://prove2.me/submissions/d445112b-5245-4bbd-ad4e-8eb84bebab34

import Mathlib

theorem solution :
    ∃ (X : Matrix (Fin 0) (Fin 1) ℝ) (Y : Matrix (Fin 1) (Fin 1) ℝ) (bR : Fin 0 → ℝ)
      (uR c : Fin 1 → ℝ) (y : Fin 1 → ℝ),
      sInf {v : EReal | ∃ x : Fin 1 → ℝ, X.mulVec x = bR ∧ Y.mulVec x = y ∧ 0 ≤ x ∧ x ≤ uR ∧
        v = ((c ⬝ᵥ x : ℝ) : EReal)} = ((-1 : ℝ) : EReal) ∧
      IsGreatest ((fun z : (Fin 0 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) =>
          bR ⬝ᵥ z.1 + y ⬝ᵥ z.2.1 + uR ⬝ᵥ z.2.2) ''
        {z | z.2.2 ≤ 0 ∧ X.transpose.mulVec z.1 + Y.transpose.mulVec z.2.1 + z.2.2 ≤ 0 ∧
          (∀ i, |z.2.1 i| ≤ 1) ∧ (∀ i, |z.2.2 i| ≤ 1)}) 0 ∧
      ∀ β : ℝ, 0 ≤ β → ∀ S : ℝ, (-1 : ℝ) < max S (β * 0) := by
  refine ⟨0, 1, 0, fun _ => 1, fun _ => -1, fun _ => 1, ?_, ?_, ?_⟩
  · have hset : {v : EReal | ∃ x : Fin 1 → ℝ, (0 : Matrix (Fin 0) (Fin 1) ℝ).mulVec x = 0 ∧
        (1 : Matrix (Fin 1) (Fin 1) ℝ).mulVec x = (fun _ => 1) ∧ 0 ≤ x ∧ x ≤ (fun _ => 1) ∧
        v = (((fun _ => (-1 : ℝ)) ⬝ᵥ x : ℝ) : EReal)} = {((-1 : ℝ) : EReal)} := by
      ext v
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, Matrix.one_mulVec]
      constructor
      · rintro ⟨x, -, hx, -, -, rfl⟩
        have : x 0 = 1 := congrFun hx 0
        simp [dotProduct, this]
      · rintro rfl
        refine ⟨fun _ => 1, ?_, rfl, fun _ => zero_le_one, le_rfl, ?_⟩
        · funext i; exact i.elim0
        · simp [dotProduct]
    rw [hset, sInf_singleton]
  · constructor
    · refine ⟨(0, 0, 0), ⟨le_rfl, by simp, by simp, by simp⟩, by simp⟩
    · rintro _ ⟨z, ⟨hzu, hP, -, -⟩, rfl⟩
      have h1 := hP 0
      have h2 := hzu 0
      simp [Matrix.mulVec, dotProduct, Matrix.one_apply] at h1 h2 ⊢
      linarith
  · intro β _ S
    rw [mul_zero]
    exact lt_of_lt_of_le (by norm_num) (le_max_right S 0)
