-- Prove2me | solution 1 for MatMulPolyBarrier.Operational.eq_5_5_5_6
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:41:24.400258+00:00
-- url     : https://prove2.me/submissions/2c26c2e7-4d03-4450-adf0-334da6c5b6b3

import Mathlib
import Definitions.hex_48.hex_55.Def_MatMulPolyBarrier_Operational_FExpr
import Definitions.hex_5b.hex_e5.Def_MatMulPolyBarrier_Operational_Fstar

set_option autoImplicit false

open MatMulPolyBarrier MatMulPolyBarrier.Operational

/-- §5.6, Eqs. (5.5)–(5.6), p. 40 (proof of Proposition 5.8): for `θ ∈ Θ` and
`{i, j, k} = {1, 2, 3}`: `p_i = θ_i / (θ_i + θ_j θ_k)`, `0 < p_i < 1`,
`p_i(1 − θ_j) + p_j(1 − θ_i) = (θ_i + θ_j)/(1 − θ_k) = 1` (5.5),
`p_i + p_j = 1 + p_i θ_j + p_j θ_i > 1` and `(1 − p_i) + p_i θ_j = p_j (1 − θ_i)` (5.6). -/
theorem solution (θ : Fin 3 → ℝ) (hθ : InTheta θ) (i j k : Fin 3) (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) :
    pExp θ i = θ i / (θ i + θ j * θ k) ∧
    0 < pExp θ i ∧ pExp θ i < 1 ∧
    pExp θ i * (1 - θ j) + pExp θ j * (1 - θ i) = (θ i + θ j) / (1 - θ k) ∧
    (θ i + θ j) / (1 - θ k) = 1 ∧
    pExp θ i + pExp θ j = 1 + pExp θ i * θ j + pExp θ j * θ i ∧
    1 < pExp θ i + pExp θ j ∧
    (1 - pExp θ i) + pExp θ i * θ j = pExp θ j * (1 - θ i) := by
  obtain ⟨hpos, hsum⟩ := hθ
  have hsum3 : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c → θ a + θ b + θ c = 1 := by
    intro a b c hab hac hbc
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all <;> linarith
  have key : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
      (a + 1 = b ∧ a + 2 = c) ∨ (a + 1 = c ∧ a + 2 = b) := by decide
  have hden : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
      (1 - θ (a + 1)) * (1 - θ (a + 2)) = θ a + θ b * θ c := by
    intro a b c hab hac hbc
    have h3 := hsum3 a b c hab hac hbc
    rcases key a b c hab hac hbc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; linear_combination (-1 : ℝ) * h3
    · rw [h1, h2]; linear_combination (-1 : ℝ) * h3
  have hi : θ i = 1 - θ j - θ k := by linarith [hsum3 i j k hij hik hjk]
  have hpi : pExp θ i = θ i / (θ i + θ j * θ k) := by
    unfold pExp; rw [hden i j k hij hik hjk]
  have hpj : pExp θ j = θ j / (θ j + θ i * θ k) := by
    unfold pExp; rw [hden j i k hij.symm hjk hik]
  have hxi := hpos i
  have hxj := hpos j
  have hxk := hpos k
  have hDi : 0 < θ i + θ j * θ k := by positivity
  have hDj : 0 < θ j + θ i * θ k := by positivity
  have hk1 : 0 < 1 - θ k := by linarith
  have hDi' : θ i + θ j * θ k = (1 - θ j) * (1 - θ k) := by rw [hi]; ring
  have hDj' : θ j + θ i * θ k = (1 - θ i) * (1 - θ k) := by rw [hi]; ring
  have hj1 : 0 < 1 - θ j := by nlinarith
  have hi1 : 0 < 1 - θ i := by nlinarith
  have h3 : pExp θ i * (1 - θ j) + pExp θ j * (1 - θ i) = (θ i + θ j) / (1 - θ k) := by
    rw [hpi, hpj, hDi', hDj']
    field_simp
  have h4 : (θ i + θ j) / (1 - θ k) = 1 := by
    rw [div_eq_one_iff_eq hk1.ne']; linarith
  have h5 : pExp θ i + pExp θ j = 1 + pExp θ i * θ j + pExp θ j * θ i := by
    linarith [h3, h4]
  have hp0 : 0 < pExp θ i := by rw [hpi]; positivity
  have hpj0 : 0 < pExp θ j := by rw [hpj]; positivity
  refine ⟨hpi, hp0, ?_, h3, h4, h5, ?_, ?_⟩
  · rw [hpi, div_lt_one hDi]; nlinarith [mul_pos hxj hxk]
  · nlinarith [mul_pos hp0 hxj, mul_pos hpj0 hxi]
  · linarith [h5]
