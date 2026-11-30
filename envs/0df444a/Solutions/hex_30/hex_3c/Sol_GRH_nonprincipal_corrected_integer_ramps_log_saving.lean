-- Prove2me | solution 1 for GRH.nonprincipal_corrected_integer_ramps_log_saving
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T03:18:26.430539+00:00
-- url     : https://prove2.me/submissions/559afc76-d384-4f1c-a4c6-805da63df415

import Theorems.hex_7d.hex_56.Thm_GRH_nonprincipal_finite_damped_prime_mass_log_saving
import Theorems.hex_c4.hex_a7.Thm_GRH_nonprincipal_damped_prime_mass_tracks_corrected_ramp
import Theorems.hex_67.hex_6d.Thm_GRH_damped_prime_mass_has_uniform_finite_cutoff
import Theorems.hex_92.hex_2c.Thm_GRH_prime_only_corrected_ramp_sqrt_error
import Mathlib
open Finset Filter ArithmeticFunction
open scoped Topology

private lemma sqrt_log {x : ℝ} (hx : 1 ≤ x) : Real.sqrt x*(1+Real.log x) ≤ 3*x := by
  have hx0 : 0<x := by linarith
  have h := Real.log_le_rpow_div hx0.le (by norm_num : (0:ℝ)<1/2)
  rw [←Real.sqrt_eq_rpow] at h
  have hs := Real.sq_sqrt hx0.le
  have hs1 : 1 ≤ Real.sqrt x := by simpa using Real.sqrt_le_sqrt hx
  have hlog : 1+Real.log x ≤ 3*Real.sqrt x := by linarith
  calc _ ≤ Real.sqrt x*(3*Real.sqrt x) := mul_le_mul_of_nonneg_left hlog (Real.sqrt_nonneg _)
       _ = _ := by nlinarith

set_option maxHeartbeats 500000 in
theorem solution (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k : ℕ in atTop,
      let b := fun n : ℕ => (χ (n:ZMod q)).re
      let c := (deriv χ.LFunction 1 / χ.LFunction 1).re
      let F := (∑ n ∈ range (k+1), vonMangoldt n*b n * max ((k:ℝ)/n-1) 0) + (k:ℝ)*c
      let P := (∑ n ∈ range (k+1) with n.Prime, Real.log n*b n * max ((k:ℝ)/n-1) 0) +
        (k:ℝ)*(c + ∑' n : ℕ, (if n.Prime then 0 else vonMangoldt n)*b n/n)
      |F| * (1+Real.log k) ≤ C*(k:ℝ) ∧ |P| * (1+Real.log k) ≤ C*(k:ℝ) := by
  obtain ⟨A,hA,hbase⟩ := GRH.nonprincipal_finite_damped_prime_mass_log_saving q χ hχ
  obtain ⟨E,hE,htrack⟩ := GRH.nonprincipal_damped_prime_mass_tracks_corrected_ramp q χ hχ
  obtain ⟨B,hB,hcompare⟩ := GRH.prime_only_corrected_ramp_sqrt_error
  let b (n : ℕ) := (χ (n:ZMod q)).re
  have hb (n : ℕ) : |b n| ≤ 1 := (Complex.abs_re_le_norm _).trans (χ.norm_le_one _)
  let c := (deriv χ.LFunction 1 / χ.LFunction 1).re
  refine ⟨A+3*E+8+3*B,by positivity,?_⟩
  filter_upwards [htrack,eventually_ge_atTop 2] with k htrack hk
  let N := k^(12*k^2)
  let u := ((k:ℝ)^2)⁻¹
  let w (n : ℕ) := (if n.Prime then Real.log n else 0)*b n*(n:ℝ)^(-u)/n*(min n k : ℕ)
  let P := (∑ n ∈ range (k+1) with n.Prime, Real.log n*b n*max ((k:ℝ)/n-1) 0) +
        (k:ℝ)*(c + ∑' n : ℕ, (if n.Prime then 0 else vonMangoldt n)*b n/n)
  let F := (∑ n ∈ range (k+1),vonMangoldt n*b n*max ((k:ℝ)/n-1) 0)+(k:ℝ)*c
  let S := ∑ n ∈ range (N+1),w n
  let W := ∑' n : ℕ,w n
  let L := 1+Real.log k
  have hN : k ≤ N := Nat.le_self_pow (by positivity) _
  have hk1 : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1≤k by omega)
  have hk0 : 0 < (k:ℝ) := by linarith
  have hL : 0 ≤ L := by dsimp [L];linarith [Real.log_nonneg hk1]
  have hLk : L ≤ 2*(k:ℝ) := by dsimp [L];linarith [Real.log_le_sub_one_of_pos hk0]
  have hS : |S| * L ≤ A*(k:ℝ) := hbase k N hk hN
  have hW : |W-S| ≤ 4/(k:ℝ) := (GRH.damped_prime_mass_has_uniform_finite_cutoff k hk b hb).2.2
  have hP : |P+W| ≤ E*Real.sqrt k := htrack.2
  have hF := (hcompare b hb).2 k (by omega) c
  have heq : (∑ n ∈ range (k+1) with n.Prime, vonMangoldt n*b n*max ((k:ℝ)/n-1) 0) =
      ∑ n ∈ range (k+1) with n.Prime, Real.log n*b n*max ((k:ℝ)/n-1) 0 := by
    apply sum_congr rfl;intro n hn
    rw [vonMangoldt_apply_prime (mem_filter.mp hn).2]
  rw [heq] at hF
  change |F-P| ≤ B*Real.sqrt k at hF
  have hprime : |P| ≤ E*Real.sqrt k+4+|S| := by
    calc |P| = |((P+W)-(W-S))-S| := by ring_nf
         _ ≤ |(P+W)-(W-S)| + |S| := abs_sub _ _
         _ ≤ _ := by linarith only [abs_sub (P+W) (W-S),hP,hW,div_le_self (by norm_num : (0:ℝ)≤4) hk1]
  have hscaled : |P| * L ≤ (A+3*E+8)*k := by
    linarith only [mul_le_mul_of_nonneg_right hprime hL,hS,
      mul_le_mul_of_nonneg_left (sqrt_log hk1) hE,hLk]
  have hfull : |F| ≤ B*Real.sqrt k+|P| := by
    calc |F| = |(F-P)+P| := by rw [sub_add_cancel]
         _ ≤ _ := (abs_add_le ..).trans (by linarith only [hF])
  change |F| * L ≤ (A+3*E+8+3*B)*k ∧ |P| * L ≤ (A+3*E+8+3*B)*k
  constructor
  · linarith only [mul_le_mul_of_nonneg_right hfull hL,hscaled,mul_le_mul_of_nonneg_left (sqrt_log hk1) hB]
  · linarith only [hscaled,mul_nonneg hB hk0.le]
