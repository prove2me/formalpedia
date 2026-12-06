-- Prove2me | solution 1 for ssc_incidence_csp_time
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:49.393925+00:00
-- url     : https://prove2.me/submissions/bcff1f00-aff2-4ff2-b00d-d58ca399c37e

import Theorems.hex_90.hex_54.Thm_ssc_csp_tensor
import Mathlib.Tactic.NormNum


theorem solution (A : ℕ) (tensor : Ssc.TensorSolver A) :
    ∃ (q : ℕ) (M : Ssc.Machine q) (c d : ℕ), 0 < c ∧
      ∀ (n p e : ℕ) (I : Ssc.IncidenceCsp n p e), 16 ≤ n → e+1 ≤ A*n → n+p ≤ A*n →
        (∀ v, (Ssc.leftEdges (Ssc.incidenceNetwork I) v).length ≤ 4) →
        (∀ j, (Ssc.rightEdges (Ssc.incidenceNetwork I) j).length ≤ ⌈(n:ℝ)^(9/10:ℝ)⌉₊) →
        let input := Ssc.encodeCsp I
        ∃ t : ℕ, Ssc.HaltsUsing M input
          (fun bits => bits.length = e+1 ∧ (Ssc.CspSat I ↔ Ssc.bitsValue bits ≠ 0))
          t ((n+input.length+2)^d) ∧
          (t:ℝ) ≤ (2:ℝ)^((c:ℝ)*Ssc.cspExponent n) * ((n+input.length+2:ℕ):ℝ)^d := by
  obtain ⟨q, M, c, d, hc, solve⟩ := tensor
  refine ⟨q, M, c, d, hc, ?_⟩
  intro n p e I hn he hp hl hr
  have hnr : (16:ℝ) ≤ n := by exact_mod_cast hn
  have hsqrt : (4:ℝ) ≤ Real.sqrt n :=
    (Real.le_sqrt' (by norm_num : (0:ℝ) < 4)).mpr (by norm_num; exact hn)
  have base : (1:ℝ) ≤ n := le_trans (by norm_num : (1:ℝ) ≤ 16) hnr
  have arity : (4:ℝ) ≤ (n:ℝ)^(9/10:ℝ) := by
    rw [Real.sqrt_eq_rpow] at hsqrt
    exact hsqrt.trans (Real.rpow_le_rpow_of_exponent_le base (by norm_num))
  have four : 4 ≤ ⌈(n:ℝ)^(9/10:ℝ)⌉₊ := by exact_mod_cast arity.trans (Nat.le_ceil _)
  have hinput : Ssc.encodeCsp I = Ssc.encodeNetwork n (e+1) (Ssc.incidenceNetwork I) := by
    simp [Ssc.encodeCsp, max_eq_right (show 8 ≤ n by omega)]
  rw [hinput]
  obtain ⟨t, run, bound⟩ := solve n (e+1) n p e (Ssc.incidenceNetwork I)
    (by omega) (by omega) he hp (by omega) (fun v => (hl v).trans four) hr
  refine ⟨t, ?_, bound⟩
  obtain ⟨conf, pos, lo, hi, bits, path, stop, out, answer, hlo, hhi, hspace, visits⟩ := run
  refine ⟨conf, pos, lo, hi, bits, path, stop, out, ⟨answer.1, ?_⟩, hlo, hhi, hspace, visits⟩
  rw [answer.2]
  exact ssc_csp_tensor I
