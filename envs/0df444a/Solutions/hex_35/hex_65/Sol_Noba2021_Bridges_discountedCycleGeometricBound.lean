-- Prove2me | solution 1 for Noba2021.Bridges.discountedCycleGeometricBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T13:51:31.205263+00:00
-- url     : https://prove2.me/submissions/b6ca1448-1fba-4863-9a6b-1a257467fbdb

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem solution (r C : ℝ≥0∞) (hr : r < 1) (hC : C < ⊤)
    (clock cash : ℕ → ℝ≥0∞) (h0 : clock 0 ≤ 1)
    (hstep : ∀ n, clock (n+1) ≤ r * clock n)
    (hcash : ∀ n, cash n ≤ C * clock n) :
    (∀ n, clock n ≤ r^n) ∧ (∑' n, cash n) < ⊤ := by
  have hc (n : ℕ) : clock n ≤ r^n := by
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      calc
        clock (n+1) ≤ r * clock n := hstep n
        _ ≤ r * r^n := by gcongr
        _ = r^(n+1) := (pow_succ' r n).symm
  refine ⟨hc,?_⟩
  have hh : (∑' n, cash n) ≤ ∑' n, C * r^n :=
    ENNReal.tsum_le_tsum (fun n => (hcash n).trans (by gcongr; exact hc n))
  apply hh.trans_lt
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_lt_top hC (tsum_geometric_lt_top.mpr hr)
