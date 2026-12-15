-- Prove2me | solution 1 for QCloneFan.eq_312
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-15T13:28:51.925877+00:00
-- url     : https://prove2.me/submissions/14b60aa3-6cc1-4520-80c2-f6bf2b8141a8

import Mathlib
import Definitions.hex_fe.hex_26.Def_QCloneFan_Gaussian

open Matrix QCloneFan

theorem eq_312_aux (s r : ℝ) (hr : r = s / 2) (h2 : s ^ 2 = 2) :
    let cx : Matrix (Fin 3) (Fin 3) ℝ := !![1, r, r; 1, -r, r; 1, 0, s]
    let cp : Matrix (Fin 3) (Fin 3) ℝ := !![1, r, -r; 1, -r, -r; -1, 0, s]
    let S : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℝ := Matrix.of fun p q =>
      if p.2 = 0 ∧ q.2 = 0 then cx p.1 q.1 else if p.2 = 1 ∧ q.2 = 1 then cp p.1 q.1 else 0
    let uAmp : Matrix (Fin 3) (Fin 3) ℂ := !![(s : ℂ), 0, 0; 0, 1, 0; 0, 0, (s : ℂ)]
    let vAmp : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 1; 0, 0, 0; 1, 0, 0]
    let uBS : Matrix (Fin 3) (Fin 3) ℂ := !![(r : ℂ), (r : ℂ), 0; (r : ℂ), -(r : ℂ), 0; 0, 0, 1]
    PreservesCCR S ∧
    S = ladderToQuad uBS 0 * ladderToQuad uAmp vAmp ∧
    (∀ x p : ℝ, let μ : Fin 3 × Fin 2 → ℝ := fun q => if q.1 = 0 then (if q.2 = 0 then x else p) else 0
      ∀ k : Fin 3, k ≠ 2 → (S *ᵥ μ) (k, 0) = x ∧ (S *ᵥ μ) (k, 1) = p) ∧
    ∀ k : Fin 3, k ≠ 2 → ∀ c d : ℝ, c ^ 2 + d ^ 2 = 1 →
      quadVariance S k c d = (1 + 2 / 1 - 2 / 2) * (1 / 2 : ℝ) := by
  intro cx cp S uAmp vAmp uBS
  subst hr
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext ⟨i, a⟩ ⟨j, b⟩
    fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
      simp [sympForm, S, cx, cp, Matrix.mul_apply, Fintype.sum_prod_type,
        Fin.sum_univ_three, Fin.sum_univ_two] <;> ring_nf <;> simp [h2] <;> norm_num
  · ext ⟨i, a⟩ ⟨j, b⟩
    fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
      simp [ladderToQuad, S, cx, cp, uBS, uAmp, vAmp, Matrix.mul_apply, Fintype.sum_prod_type,
        Fin.sum_univ_three, Fin.sum_univ_two] <;> ring_nf <;> simp [h2]
  · intro x p μ k hk
    fin_cases k
    · simp [μ, S, cx, cp, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        Fin.sum_univ_two]
    · simp [μ, S, cx, cp, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        Fin.sum_univ_two]
    · exact absurd rfl hk
  · intro k hk c d hcd
    fin_cases k
    · simp [quadVariance, S, cx, cp, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two]
      linear_combination (1 / 4 * c ^ 2 + 1 / 4 * d ^ 2) * h2 + hcd
    · simp [quadVariance, S, cx, cp, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two]
      linear_combination (1 / 4 * c ^ 2 + 1 / 4 * d ^ 2) * h2 + hcd
    · exact absurd rfl hk

theorem solution :
    let r : ℝ := (Real.sqrt 2)⁻¹
    let cx : Matrix (Fin 3) (Fin 3) ℝ := !![1, r, r; 1, -r, r; 1, 0, Real.sqrt 2]
    let cp : Matrix (Fin 3) (Fin 3) ℝ := !![1, r, -r; 1, -r, -r; -1, 0, Real.sqrt 2]
    let S : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℝ := Matrix.of fun p q =>
      if p.2 = 0 ∧ q.2 = 0 then cx p.1 q.1 else if p.2 = 1 ∧ q.2 = 1 then cp p.1 q.1 else 0
    let uAmp : Matrix (Fin 3) (Fin 3) ℂ := !![(Real.sqrt 2 : ℂ), 0, 0; 0, 1, 0; 0, 0, (Real.sqrt 2 : ℂ)]
    let vAmp : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 1; 0, 0, 0; 1, 0, 0]
    let uBS : Matrix (Fin 3) (Fin 3) ℂ := !![(r : ℂ), (r : ℂ), 0; (r : ℂ), -(r : ℂ), 0; 0, 0, 1]
    PreservesCCR S ∧
    S = ladderToQuad uBS 0 * ladderToQuad uAmp vAmp ∧
    (∀ x p : ℝ, let μ : Fin 3 × Fin 2 → ℝ := fun q => if q.1 = 0 then (if q.2 = 0 then x else p) else 0
      ∀ k : Fin 3, k ≠ 2 → (S *ᵥ μ) (k, 0) = x ∧ (S *ᵥ μ) (k, 1) = p) ∧
    ∀ k : Fin 3, k ≠ 2 → ∀ c d : ℝ, c ^ 2 + d ^ 2 = 1 →
      quadVariance S k c d = (1 + 2 / 1 - 2 / 2) * (1 / 2 : ℝ) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
    have : Real.sqrt 2 ≠ 0 := by positivity
    field_simp; linarith
  exact eq_312_aux (Real.sqrt 2) (Real.sqrt 2)⁻¹ hr h2
