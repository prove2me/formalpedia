-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Guide.eq2_from_entry_count
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:36:48.895248+00:00
-- url     : https://prove2.me/submissions/46b22c30-ead7-4a97-9708-910e119dc54f

import Mathlib.Data.Nat.Log
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

set_option autoImplicit false

theorem solution (n d K : ℕ) (hd : 1 ≤ d) (hK : K ≤ Nat.log 2 n)
    (L t fX bX Ncomp : ℝ) (hL : 0 < L) (ht : 0 ≤ t) (hf : 0 ≤ fX)
    -- every component of T[X] has mass at most t
    (hmass : bX ≤ t * Ncomp)
    -- Lemma 2.3 with τ = L/(4d): at most (1 + K) f(X)/τ guide edges (= components) enter X
    (hcount : Ncomp ≤ (1 + K) * fX / (L / (4 * d))) :
    -- the sharper coefficient 4d(1 + K) ...
    bX ≤ 4 * d * (1 + K) * t * fX / L ∧
    -- ... and the displayed C_d = 4d(3 + ⌈log₂ n⌉) of Eq. (2)
    bX ≤ 4 * d * (3 + Nat.clog 2 n) * t * fX / L := by
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (1 + K) * fX / (L / (4 * d)) = 4 * d * (1 + K) * fX / L := by
    field_simp
  rw [h1] at hcount
  have first : bX ≤ 4 * d * (1 + K) * t * fX / L := by
    calc bX ≤ t * Ncomp := hmass
      _ ≤ t * (4 * d * (1 + K) * fX / L) := mul_le_mul_of_nonneg_left hcount ht
      _ = 4 * d * (1 + K) * t * fX / L := by ring
  refine ⟨first, le_trans first ?_⟩
  have hKc : (K : ℝ) ≤ 2 + Nat.clog 2 n := by
    have : K ≤ Nat.clog 2 n := le_trans hK (Nat.log_le_clog 2 n)
    have : (K : ℝ) ≤ Nat.clog 2 n := by exact_mod_cast this
    linarith
  apply div_le_div_of_nonneg_right _ hL.le
  have hpos : (0 : ℝ) ≤ 4 * d * t * fX := by positivity
  nlinarith
