-- Prove2me | solution 1 for ReportDepSP.Honesty.exists_rho_of_not_condition3
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:53:20.885034+00:00
-- url     : https://prove2.me/submissions/84191f30-6d5a-429c-aa81-268a2eb4a03f

import Mathlib
import Definitions.hex_b1.hex_af.Def_ReportDepSP_Honesty_Setting

open Finset ReportDepSP.Honesty

theorem solution {n : ℕ} (P : (Fin n → Bool) → ℝ) (Rt : Equiv.Perm (Fin n))
    (v : Fin n → ℝ) (rbar : Fin n)
    (hviol : ∑ r ∈ Iic rbar, (matchProb P 1 r - matchProb P Rt r) < 0) :
    ∃ ρ : Fin n → ℝ, StrictAnti ρ ∧ payoff v ρ P 1 < payoff v ρ P Rt := by
  let mass (R : Equiv.Perm (Fin n)) := ∑ r ∈ Iic rbar, matchProb P R r
  rw [sum_sub_distrib] at hviol
  have hgap : 0 < mass Rt - mass 1 := sub_pos.mpr (sub_neg.mp hviol)
  let base (r : Fin n) : ℝ := -(r.val : ℝ)
  obtain ⟨M, hM⟩ := exists_gt (max 0
    ((payoff v base P 1 - payoff v base P Rt) / (mass Rt - mass 1)))
  have hpos : 0 < M := (le_max_left _ _).trans_lt hM
  have hgain := (div_lt_iff₀ hgap).mp ((le_max_right _ _).trans_lt hM)
  let ρ (r : Fin n) := base r + if r ≤ rbar then M else 0
  refine ⟨ρ, ?_, ?_⟩
  · intro i j hij
    have hb : base j < base i := neg_lt_neg (Nat.cast_lt.mpr (Fin.lt_def.mp hij))
    refine add_lt_add_of_lt_of_le hb ?_
    by_cases hj : j ≤ rbar
    · rw [if_pos hj, if_pos (hij.le.trans hj)]
    · rw [if_neg hj]
      split
      · exact hpos.le
      · exact le_rfl
  · have hpref : univ.filter (fun r => r ≤ rbar) = Iic rbar := by
      ext r
      simp
    have hsum (R : Equiv.Perm (Fin n)) :
        payoff v ρ P R = payoff v base P R + mass R * M := by
      unfold payoff mass
      rw [sum_mul, ← hpref, sum_filter, ← sum_add_distrib]
      apply sum_congr rfl
      intro r _
      simp only [ρ, ← add_assoc, mul_add, mul_ite, mul_zero]
    rw [hsum, hsum]
    linarith only [hgain]
