-- Prove2me | solution 3 for StudentTeacher976.Adaptivity.polynomial_conversion_fixed_points
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T06:16:00.970906+00:00
-- url     : https://prove2.me/submissions/b19c8d7b-d92d-48e9-817b-dad9595179de

import Theorems.hex_9b.hex_13.Thm_StudentTeacher976_Adaptivity_normalized_size_gap_tends_to_neg_one
import Theorems.hex_0a.hex_b5.Thm_StudentTeacher976_Adaptivity_sublinear_fixed_point_exponent_bound
import Theorems.hex_63.hex_4e.Thm_StudentTeacher976_Adaptivity_bounded_monotone_conversion_crossing
import Mathlib.Tactic.NormNum

set_option autoImplicit false

section
open Filter StudentTeacher976.Adaptivity
open scoped Topology
theorem solution (g : ℕ → ℕ) (hg : Monotone g)
    (ε : ℝ) (hε : 0 < ε)
    (hbound : ∀ m : ℕ, 0 < m → 1 ≤ g m ∧ (g m : ℝ) ≤ (m : ℝ) ^ (1 - ε)) :
    ∃ d : ℕ, ∀ n : ℕ, 0 < n → ∃ k : ℕ,
      0 < k ∧ k ≤ (n + 1) ^ d ∧ k = g (n * k) := by
  obtain ⟨d,hd⟩ := exists_nat_gt ((1-ε)/ε)
  refine ⟨d,?_⟩
  intro n hn
  have hlim := normalized_size_gap_tends_to_neg_one g ε hε (fun s hs=>(hbound s hs).2) n hn
  have hnegative : ∀ᶠk : ℕ in atTop,(sizeGap g n k : ℝ)/(k : ℝ)<0 :=
    hlim.eventually (Iio_mem_nhds (by norm_num : (-1 : ℝ)<0))
  obtain ⟨N,hN⟩ := eventually_atTop.1 hnegative
  let B := max 1 N
  have hB : 0<B := by dsimp [B];omega
  have hr := hN B (le_max_right 1 N)
  have hgap : (sizeGap g n B : ℝ)<0 := by
    have hh := (div_lt_iff₀ (show (0 : ℝ)<B by exact_mod_cast hB)).mp hr
    simpa using hh
  have hend : g (n*B)≤B := by
    simp only [sizeGap,Int.cast_sub,Int.cast_natCast] at hgap
    have hh : g (n*B)<B := by exact_mod_cast (sub_neg.mp hgap)
    exact hh.le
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
