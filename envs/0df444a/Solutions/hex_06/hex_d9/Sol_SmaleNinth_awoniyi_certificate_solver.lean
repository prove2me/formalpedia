-- Prove2me | solution 1 for SmaleNinth.awoniyi_certificate_solver
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T12:29:08.598646+00:00
-- url     : https://prove2.me/submissions/03266d85-2908-4b5d-85af-a0610eff0f0b
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_6e.hex_77.Thm_Polyhedral_gale_alternative
import Theorems.hex_c1.hex_11.Thm_SmaleNinth_oai_feasibility_real
import Theorems.hex_bc.hex_29.Thm_SmaleNinth_real_ram_of_oai_program

open Matrix LinearOptimization OAI.Optimization.LinearProgramming SmaleNinth

private theorem signedFeasible {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    (∃ x, Feasible (-A) (-b) x) ↔ (polyhedron A b).Nonempty := by
  change (∃ x, (-A) *ᵥ x ≤ -b) ↔ ∃ x, b ≤ A *ᵥ x
  simp only [Matrix.neg_mulVec, neg_le_neg_iff]

private theorem transposeSum {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) :
    (-A)ᵀ *ᵥ y = 0 ↔ ∀ k, ∑ i, y i * A i k = 0 := by
  change (-Aᵀ) *ᵥ y = 0 ↔ _
  rw [Matrix.neg_mulVec, neg_eq_zero]
  simp only [funext_iff, Matrix.mulVec, Matrix.transpose_apply, dotProduct, Pi.zero_apply, mul_comm]

private theorem positiveSum {m : ℕ} (b y : Fin m → ℝ) :
    y ⬝ᵥ (-b) < 0 ↔ 0 < ∑ i, y i * b i := by
  change y ⬝ᵥ (-b) < 0 ↔ 0 < y ⬝ᵥ b
  rw [dotProduct_neg, neg_lt_zero]

private theorem dualIff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    (¬ (polyhedron A b).Nonempty) ↔
      ∃ y : Fin m → ℝ, (∀ i, 0 ≤ y i) ∧ (∀ k, ∑ i, y i * A i k = 0) ∧ 0 < ∑ i, y i * b i := by
  simpa only [show (∃ x, ∀ i, ((-A) *ᵥ x) i ≤ (-b) i) ↔ (polyhedron A b).Nonempty
      from signedFeasible A b, transposeSum, positiveSum] using
    (xor_iff_not_iff').mp (Polyhedral.gale_alternative (-A) (-b))

theorem solution :
    ∃ (R : RAMProgram) (C d : ℕ),
      ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ),
        ∃ result : Bool,
          RAMDecidesInTime R (encodeLP A b) (C * (m * n + m + 2) ^ d) result ∧
          (result = true ↔
            ∃ (x : Fin n → ℝ) (y : Fin m → ℝ),
              x ∈ polyhedron A b ∧
              (∀ i, 0 ≤ y i) ∧
              (∀ k, ∑ i, y i * A i k = 0) ∧
              (∀ i, y i * ((A.mulVec x) i - b i) = 0)) ∧
          (result = false ↔
            ∃ y : Fin m → ℝ,
              (∀ i, 0 ≤ y i) ∧
              (∀ k, ∑ i, y i * A i k = 0) ∧
              0 < ∑ i, y i * b i) := by
  obtain ⟨p, c, e, run⟩ := SmaleNinth.oai_feasibility_real
  obtain ⟨R, C, d, compile⟩ := SmaleNinth.real_ram_of_oai_program p c e
  refine ⟨R, C, d, ?_⟩
  intro m n A b
  have traces (hm : 0 < m) (hn : 0 < n) := run m n hm hn (-A) (-b)
  obtain ⟨result, execution, correct⟩ := compile m n A b (fun hm hn => by
    obtain ⟨k, t, trace, steps, result⟩ := traces hm hn
    refine ⟨k, t, trace, steps, ?_⟩
    rcases result with ⟨htag, hx⟩ | ⟨htag, hy⟩
    · exact ⟨0, htag, iff_of_true rfl ⟨_, hx⟩⟩
    · let y := readVector (t (Fin.last k)) 0 m
      have dual := (dualIff A b).mpr ⟨y, fun i => hy.1 i, (transposeSum A y).mp hy.2.1,
        (positiveSum b y).mp (by simpa only [dotProduct_comm] using hy.2.2.1)⟩
      exact ⟨1, htag, iff_of_false (by decide) (fun hx => dual ((signedFeasible A b).mp hx))⟩)
  refine ⟨result, execution, correct.trans ?_, (show result = false ↔ ¬ (polyhedron A b).Nonempty by
    rw [← correct]
    cases result <;> simp).trans (dualIff A b)⟩
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, 0, hx, by simp, by simp, by simp⟩
  · rintro ⟨x, _, hx, _⟩
    exact ⟨x, hx⟩
