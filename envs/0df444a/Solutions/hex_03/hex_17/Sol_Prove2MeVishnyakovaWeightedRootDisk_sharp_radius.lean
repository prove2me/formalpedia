-- Prove2me | solution 1 for Prove2MeVishnyakovaWeightedRootDisk.sharp_radius
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:56:54.108039+00:00
-- url     : https://prove2.me/submissions/e77fcdf5-804a-4aa9-828c-841536609180

import Definitions.hex_30.hex_d1.Def_Prove2MeVishnyakovaWeightedRootDisk

open Prove2MeVishnyakovaWeightedRootDisk

open scoped BigOperators

namespace P2M_0317c297

open Polynomial Finset

/-- evaluated falling factorial `z (z-1) ... (z-k+1)` -/
noncomputable def Pf (z : ℂ) (k : ℕ) : ℂ := ∏ i ∈ range k, (z - i)

/-- rising factorial `b (b+1) ... (b+k-1)` -/
noncomputable def Rf (b : ℂ) (k : ℕ) : ℂ := ∏ i ∈ range k, (b + i)

noncomputable def F (n : ℕ) (z b : ℂ) : ℂ :=
  ∑ k ∈ range (n + 1), (n.choose k : ℂ) * Pf z k / Rf b k

lemma Rf_ne_zero (b : ℂ) (hb : ∀ i : ℕ, b + i ≠ 0) (k : ℕ) : Rf b k ≠ 0 := by
  unfold Rf
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => hb i)

lemma Pf_succ (z : ℂ) (k : ℕ) : Pf z (k + 1) = z * Pf (z - 1) k := by
  unfold Pf
  rw [Finset.prod_range_succ']
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, sub_zero]
  rw [mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  ring

lemma Rf_succ' (b : ℂ) (k : ℕ) : Rf b (k + 1) = b * Rf (b + 1) k := by
  unfold Rf
  rw [Finset.prod_range_succ']
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero]
  rw [mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  ring

lemma Rf_succ (b : ℂ) (k : ℕ) : Rf b (k + 1) = Rf b k * (b + k) := by
  unfold Rf
  rw [Finset.prod_range_succ]

theorem F_eq : ∀ (n : ℕ) (z b : ℂ), (∀ i : ℕ, b + i ≠ 0) →
    F n z b = Rf (z + b) n / Rf b n := by
  intro n
  induction n with
  | zero => intro z b hb; simp [F, Pf, Rf]
  | succ n ih =>
    intro z b hb
    have hb1 : ∀ i : ℕ, (b + 1) + i ≠ 0 := by
      intro i
      have := hb (i + 1)
      push_cast at this
      rwa [add_assoc, add_comm (1:ℂ)]
    have h0 : b ≠ 0 := by simpa using hb 0
    have key : F (n + 1) z b = z / b * F n (z - 1) (b + 1) + F n z b := by
      have hF : F n z b = ∑ k ∈ range (n + 2), (n.choose k : ℂ) * Pf z k / Rf b k := by
        unfold F
        rw [Finset.sum_range_succ _ (n + 1)]
        simp [Nat.choose_succ_self]
      rw [hF]
      unfold F
      rw [Finset.sum_range_succ' _ (n + 1), Finset.sum_range_succ' _ (n + 1)]
      simp only [Nat.choose_succ_succ, Nat.cast_add, add_mul, add_div, Finset.sum_add_distrib]
      rw [Finset.mul_sum]
      have hk : ∀ k, (n.choose k : ℂ) * Pf z (k + 1) / Rf b (k + 1)
          = z / b * ((n.choose k : ℂ) * Pf (z - 1) k / Rf (b + 1) k) := by
        intro k
        have := Rf_ne_zero (b + 1) hb1 k
        rw [Pf_succ, Rf_succ']
        field_simp
      simp only [hk]
      simp [Pf, Rf]
      ring
    rw [key, ih (z - 1) (b + 1) hb1, ih z b hb]
    have hR := Rf_ne_zero b hb n
    have hR1 := Rf_ne_zero (b + 1) hb1 n
    have hbn : b + n ≠ 0 := hb n
    rw [show z - 1 + (b + 1) = z + b by ring, Rf_succ (z + b) n]
    have e1 : Rf b (n + 1) = b * Rf (b + 1) n := Rf_succ' b n
    have e2 : Rf b (n + 1) = Rf b n * (b + n) := Rf_succ b n
    have e3 : b * Rf (b + 1) n = Rf b n * (b + n) := by rw [← e1, e2]
    rw [e2]
    field_simp
    have e4 : Rf (b + 1) n = Rf b n * (b + n) / b := by
      field_simp
      linear_combination e3
    rw [e4]
    field_simp
    ring

end P2M_0317c297

open P2M_0317c297 Polynomial

theorem solution (n : ℕ) (hn : 1 ≤ n) (b : ℝ) (hb : 0 < b) :
    ∃ (a : Fin n → ℝ) (z : ℂ), (∀ i, a i ∈ Set.Icc (0 : ℝ) 1) ∧
      (interpolation b a).eval z = 0 ∧ ‖z‖ = (n : ℝ) - 1 + b := by
  refine ⟨fun _ => 1, ((-((n : ℝ) - 1 + b) : ℝ) : ℂ), fun _ => ⟨zero_le_one, le_refl _⟩, ?_, ?_⟩
  · have htr : transformed (fun _ : Fin n => (1 : ℝ)) = (X + 1) ^ n := by
      unfold transformed
      simp [Finset.prod_const]
    have hev : (interpolation b (fun _ : Fin n => (1 : ℝ))).eval
        (((-((n : ℝ) - 1 + b) : ℝ) : ℂ)) = F n (((-((n : ℝ) - 1 + b) : ℝ) : ℂ)) (b : ℂ) := by
      unfold interpolation F
      rw [Polynomial.eval_finsetSum]
      apply Finset.sum_congr rfl
      intro k _
      rw [htr, Polynomial.coeff_X_add_one_pow]
      simp [falling, rising, Pf, Rf, Polynomial.eval_prod]
      ring
    rw [hev, F_eq]
    · have : Rf ((((-((n : ℝ) - 1 + b) : ℝ) : ℂ)) + (b : ℂ)) n = 0 := by
        unfold Rf
        apply Finset.prod_eq_zero (i := n - 1) (Finset.mem_range.mpr (by omega))
        push_cast [Nat.cast_sub hn]
        ring
      rw [this, zero_div]
    · intro i
      have : (0 : ℝ) < b + i := by positivity
      exact_mod_cast this.ne'
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos]
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
