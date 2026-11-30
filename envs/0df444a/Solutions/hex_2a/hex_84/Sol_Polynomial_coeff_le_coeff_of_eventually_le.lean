-- Prove2me | solution 1 for Polynomial.coeff_le_coeff_of_eventually_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:54:09.467294+00:00
-- url     : https://prove2.me/submissions/96299e85-dbc5-49a1-be4f-c5cbdf9c8b59

import Mathlib
import Definitions.hex_e3.hex_ae.Def_Nikodym_LowerBound_Algebra_PolyAsymptotics
import Theorems.hex_d0.hex_b0.Thm_Polynomial_coeff_nonneg_of_eventually_nonneg

set_option autoImplicit true
open Polynomial
open Filter
namespace Polynomial
theorem _root_.solution {p q : ℚ[X]} {n : ℕ} (hp : p.natDegree ≤ n)
    (hq : q.natDegree ≤ n) (h : ∀ᶠ t : ℕ in atTop, p.eval (t : ℚ) ≤ q.eval (t : ℚ)) :
    p.coeff n ≤ q.coeff n := by
  have hd : (q - p).natDegree ≤ n := (natDegree_sub_le q p).trans (max_le hq hp)
  have := coeff_nonneg_of_eventually_nonneg hd (h.mono fun t ht ↦ by rw [eval_sub]; linarith)
  rw [coeff_sub] at this
  linarith
end Polynomial
