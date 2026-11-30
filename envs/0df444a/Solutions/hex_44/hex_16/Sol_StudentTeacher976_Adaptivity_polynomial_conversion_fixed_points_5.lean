-- Prove2me | solution 5 for StudentTeacher976.Adaptivity.polynomial_conversion_fixed_points
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T07:12:31.422136+00:00
-- url     : https://prove2.me/submissions/b007e79c-0c65-4044-bf52-00d355b494e6

import Theorems.hex_6f.hex_68.Thm_StudentTeacher976_Adaptivity_qualitative_sublinear_monotone_fixed_points
import Theorems.hex_9b.hex_13.Thm_StudentTeacher976_Adaptivity_normalized_size_gap_tends_to_neg_one
import Theorems.hex_0a.hex_b5.Thm_StudentTeacher976_Adaptivity_sublinear_fixed_point_exponent_bound
import Mathlib.Tactic.NormNum

set_option autoImplicit false

section
set_option autoImplicit false
open Filter StudentTeacher976.Adaptivity
open scoped Topology
theorem solution (g : ℕ → ℕ) (hg : Monotone g)
    (ε : ℝ) (hε : 0 < ε)
    (hbound : ∀ m : ℕ, 0 < m → 1 ≤ g m ∧ (g m : ℝ) ≤ (m : ℝ) ^ (1 - ε)) :
    ∃ d : ℕ, ∀ n : ℕ, 0 < n → ∃ k : ℕ,
      0 < k ∧ k ≤ (n + 1) ^ d ∧ k = g (n * k) := by
  have hlim := (normalized_size_gap_tends_to_neg_one g ε hε
    (fun s hs => (hbound s hs).2) 1 (by omega)).add (tendsto_const_nhds (x := (1 : ℝ)))
  have hlim' : Tendsto (fun m : ℕ => (sizeGap g 1 m : ℝ)/(m : ℝ)+1) atTop (𝓝 0) := by
    simpa using hlim
  have hsub : Tendsto (fun m : ℕ => (g m : ℝ)/(m : ℝ)) atTop (𝓝 0) := by
    apply hlim'.congr'
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    simp only [sizeGap, Nat.one_mul, Int.cast_sub, Int.cast_natCast, sub_div,
      div_self hmR, sub_add_cancel]
  obtain ⟨d,hd⟩ := exists_nat_gt ((1-ε)/ε)
  refine ⟨d,?_⟩
  intro n hn
  obtain ⟨k,hk,hfix⟩ := qualitative_sublinear_monotone_fixed_points g hg
    (fun s hs => (hbound s hs).1) hsub n hn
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
