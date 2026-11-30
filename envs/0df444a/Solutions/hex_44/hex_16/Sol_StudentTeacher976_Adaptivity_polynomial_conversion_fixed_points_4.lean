-- Prove2me | solution 4 for StudentTeacher976.Adaptivity.polynomial_conversion_fixed_points
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T06:19:55.431982+00:00
-- url     : https://prove2.me/submissions/b55b2c24-85d5-4a85-b8e3-7fa029c935ee

import Theorems.hex_05.hex_34.Thm_StudentTeacher976_Adaptivity_sublinear_size_gap_eventually_negative_with_margin
import Theorems.hex_0a.hex_b5.Thm_StudentTeacher976_Adaptivity_sublinear_fixed_point_exponent_bound
import Theorems.hex_63.hex_4e.Thm_StudentTeacher976_Adaptivity_bounded_monotone_conversion_crossing
import Mathlib.Tactic.NormNum

set_option autoImplicit false

section
open StudentTeacher976.Adaptivity
theorem solution (g : ℕ → ℕ) (hg : Monotone g)
    (ε : ℝ) (hε : 0 < ε)
    (hbound : ∀ m : ℕ, 0 < m → 1 ≤ g m ∧ (g m : ℝ) ≤ (m : ℝ) ^ (1 - ε)) :
    ∃ d : ℕ, ∀ n : ℕ, 0 < n → ∃ k : ℕ,
      0 < k ∧ k ≤ (n + 1) ^ d ∧ k = g (n * k) := by
  obtain ⟨d,hd⟩ := exists_nat_gt ((1-ε)/ε)
  refine ⟨d,?_⟩
  intro n hn
  obtain ⟨B,hB,hTail⟩ := sublinear_size_gap_eventually_negative_with_margin g ε hε
    (fun s hs=>(hbound s hs).2) n hn 0
  have hend : g (n*B)≤B := (show g (n*B)<B by simpa using hTail B le_rfl).le
  obtain ⟨k,hk,hkB,hfix⟩ := bounded_monotone_conversion_crossing g hg n B
    (hbound n hn).1 hB hend
  refine ⟨k,hk,?_,hfix⟩
  have hexp := sublinear_fixed_point_exponent_bound g ε hε (fun s hs=>(hbound s hs).2) n k hn hk hfix
  have hnR : (1 : ℝ)≤n := by exact_mod_cast hn
  have hpow := Real.rpow_le_rpow_of_exponent_le hnR hd.le
  have hbase : (n : ℝ)^(d : ℝ)≤((n+1 : ℕ) : ℝ)^(d : ℝ) :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.le_succ n) (by positivity)
  have hcap := hexp.trans (hpow.trans hbase)
  rw [Real.rpow_natCast] at hcap
  exact_mod_cast hcap
end
