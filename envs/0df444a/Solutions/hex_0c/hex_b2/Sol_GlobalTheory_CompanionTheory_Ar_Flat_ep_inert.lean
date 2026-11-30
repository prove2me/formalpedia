-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.ep_inert
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:09:43.107426+00:00
-- url     : https://prove2.me/submissions/6a7b3543-7413-45fc-b768-cf799e467c18

import Definitions.hex_a4.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EpInert
import Mathlib
import Mathlib.Tactic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
theorem _root_.solution : ∀ (p N j : ℕ), 2 ≤ p → j ≤ N → HasSum (fun n : ℕ => (if Even (n + 1) then (j : ℝ) else (N : ℝ) - j) / (p : ℝ) ^ (n + 1)) ((j : ℝ) / ((p : ℝ) - 1) + ((N : ℝ) - 2 * j) * p / ((p : ℝ) ^ 2 - 1)) ∧ |((N : ℝ) - 2 * j) * p / ((p : ℝ) ^ 2 - 1)| ≤ N / ((p : ℝ) - 1)  := by
  intro p N j hp hj
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hj' : (j:ℝ) ≤ N := by exact_mod_cast hj
  have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
  have h1 : (p:ℝ) - 1 ≠ 0 := by intro h; linarith
  have h2 : (p:ℝ)^2 - 1 ≠ 0 := by intro h; nlinarith
  have hp0 : (p:ℝ) ≠ 0 := by intro h; linarith
  constructor
  · set r : ℝ := ((p:ℝ)^2)⁻¹ with hr
    have hr1 : r < 1 := inv_lt_one_of_one_lt₀ (by nlinarith)
    have hr0 : 0 ≤ r := by positivity
    have hg := hasSum_geometric_of_lt_one hr0 hr1
    have he : HasSum (fun k : ℕ => (if Even (2*k + 1) then (j : ℝ) else (N : ℝ) - j) / (p : ℝ) ^ (2*k + 1)) (((N:ℝ) - j) / p * (1-r)⁻¹) := by
      refine (hg.mul_left (((N:ℝ) - j) / p)).congr_fun fun k => ?_
      rw [if_neg (by simp [parity_simps]), hr, inv_pow, ← pow_mul, pow_succ]
      field_simp
    have ho : HasSum (fun k : ℕ => (if Even (2*k + 1 + 1) then (j : ℝ) else (N : ℝ) - j) / (p : ℝ) ^ (2*k + 1 + 1)) ((j:ℝ) / p^2 * (1-r)⁻¹) := by
      refine (hg.mul_left ((j:ℝ) / p^2)).congr_fun fun k => ?_
      rw [if_pos (by simp [parity_simps]), hr, inv_pow, ← pow_mul, pow_succ, pow_succ]
      field_simp
    have := HasSum.even_add_odd (f := fun n : ℕ => (if Even (n + 1) then (j : ℝ) else (N : ℝ) - j) / (p : ℝ) ^ (n + 1)) he ho
    convert this using 1
    have h3 : 1 - r = ((p:ℝ)^2 - 1) / (p:ℝ)^2 := by rw [hr]; field_simp
    rw [h3, inv_div]
    field_simp
    ring
  · have h2' : (0:ℝ) < (p:ℝ)^2 - 1 := by nlinarith
    have h1' : (0:ℝ) < (p:ℝ) - 1 := by linarith
    rw [abs_div, abs_mul, abs_of_pos h2', abs_of_nonneg (by linarith : (0:ℝ) ≤ p), div_le_div_iff₀ h2' h1']
    have h4 : |(N:ℝ) - 2*j| ≤ N := by rw [abs_le]; constructor <;> linarith
    have : |(N:ℝ) - 2*j| * p * (p - 1) ≤ N * p * (p-1) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4 (by linarith)) h1'.le
    refine this.trans ?_
    have : (0:ℝ) ≤ N := Nat.cast_nonneg N
    nlinarith [mul_nonneg this h1'.le]
