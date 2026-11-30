-- Prove2me | solution 1 for CasiniHuerta.Current.conformal_h_form
-- status  : ACCEPTED   (prove)
-- author  : @naimengye
-- created : 2026-11-25T18:41:21.983498+00:00
-- url     : https://prove2.me/submissions/786d533e-18cb-4150-9b3a-40871a071297

import Mathlib
import Definitions.hex_de.hex_29.Def_CasiniHuerta_Current_hFunction

open CasiniHuerta.Current

theorem solution (D : ℕ) (hD : 3 ≤ D) (c : ℝ) :
    (∀ H : ℝ → ℝ, (∀ l : ℝ, 0 < l → DifferentiableAt ℝ H l) → IsHFor D (fun _ => c) H →
      ∃ k : ℝ, ∀ l : ℝ, 0 < l → H l = -conformalConst D c / l ^ (2 * D - 4) + k) ∧
    IsHFor D (fun _ => c) (fun l => -conformalConst D c / l ^ (2 * D - 4)) := by
  obtain ⟨n, rfl⟩ : ∃ n, D = n + 3 := ⟨D - 3, by omega⟩
  have e4 : 2 * (n + 3) - 4 = 2 * n + 2 := by omega
  have e3 : 2 * (n + 3) - 3 = 2 * n + 3 := by omega
  rw [e4]
  unfold IsHFor
  rw [e3]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hD1 : (((n + 3 : ℕ) : ℝ) - 1) ≠ 0 := by push_cast; exact ne_of_gt (by linarith)
  set P : ℝ → ℝ := fun l => -conformalConst (n + 3) c / l ^ (2 * n + 2) with hPdef
  have hP : ∀ l : ℝ, 0 < l →
      HasDerivAt P (c / (((n + 3 : ℕ) : ℝ) - 1) / l ^ (2 * n + 3)) l := by
    intro l hl
    have hl0 : l ≠ 0 := hl.ne'
    have h := ((hasDerivAt_pow (2 * n + 2) l).inv (pow_ne_zero _ hl0)).const_mul
      (-conformalConst (n + 3) c)
    have hfun : P = fun y => -conformalConst (n + 3) c * (fun x => x ^ (2 * n + 2))⁻¹ y := by
      funext x; simp [hPdef, div_eq_mul_inv]
    rw [hfun]
    refine h.congr_deriv ?_
    · simp only [conformalConst]
      have : (2 * n + 2 - 1) = 2 * n + 1 := by omega
      rw [this]
      push_cast
      have h1 : ((n : ℝ) + 3 - 1) ≠ 0 := ne_of_gt (by linarith)
      have h2 : ((n : ℝ) + 3 - 2) ≠ 0 := ne_of_gt (by linarith)
      field_simp
      ring
  have hPd : ∀ l : ℝ, 0 < l → (((n + 3 : ℕ) : ℝ) - 1) * l ^ (2 * n + 3) * deriv P l = c := by
    intro l hl
    rw [(hP l hl).deriv]
    have h1 := hD1
    have : l ^ (2 * n + 3) ≠ 0 := pow_ne_zero _ hl.ne'
    field_simp
  refine ⟨fun H hH hHC => ?_, fun l hl => (hPd l hl).symm⟩
  obtain ⟨k, hk⟩ := (isOpen_Ioi (a := (0 : ℝ))).exists_eq_add_of_deriv_eq
    (convex_Ioi 0).isPreconnected
    (fun x hx => (hH x hx).differentiableWithinAt)
    (fun x hx => (hP x hx).differentiableAt.differentiableWithinAt)
    (f := H) (g := P) (by
      intro l hl
      have hl : (0 : ℝ) < l := hl
      have e1 := hHC l hl
      have e2 := hPd l hl
      have h1 := hD1
      have : l ^ (2 * n + 3) ≠ 0 := pow_ne_zero _ hl.ne'
      have : (((n + 3 : ℕ) : ℝ) - 1) * l ^ (2 * n + 3) ≠ 0 := mul_ne_zero h1 this
      exact mul_left_cancel₀ this (e2.trans e1).symm)
  exact ⟨k, fun l hl => hk hl⟩
