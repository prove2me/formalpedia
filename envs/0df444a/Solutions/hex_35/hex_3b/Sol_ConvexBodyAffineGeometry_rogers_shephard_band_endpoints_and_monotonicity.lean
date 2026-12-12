-- Prove2me | solution 1 for ConvexBodyAffineGeometry.rogers_shephard_band_endpoints_and_monotonicity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:49:37.743082+00:00
-- url     : https://prove2.me/submissions/58ff0063-5d5d-44c0-8a6e-22cd68fcfd91

import Definitions.hex_82.hex_5d.Def_ConvexBodyAffineGeometry_9X3A1C
import Theorems.hex_cd.hex_88.Thm_ConvexBodyAffineGeometry_binomPrefix_mono
import Theorems.hex_d7.hex_24.Thm_ConvexBodyAffineGeometry_binom_pascal_sym
import Theorems.hex_e5.hex_d2.Thm_ConvexBodyAffineGeometry_binom_row_sum_pow2
import Theorems.hex_68.hex_32.Thm_ConvexBodyAffineGeometry_choose_pos
import Theorems.hex_e3.hex_d6.Thm_ConvexBodyAffineGeometry_choose_sym
import Theorems.hex_e0.hex_a6.Thm_ConvexBodyAffineGeometry_rogers_shephard_band_recurrence

open ConvexBodyAffineGeometry

theorem solution (n : Nat) (hn : 1 ≤ n) :
    rsBand n 0 = 2 ^ n ∧
    rsBand n n = choose (2 * n) n ∧
    rsBand n (n - 1) = choose (2 * n) n ∧
    (∀ k, k + 1 < n → rsBand n k < rsBand n (k + 1)) := by
  have h0 : rsBand n 0 = 2 ^ n := by
    simp only [rsBand, ↓reduceIte]
    exact binom_row_sum_pow2 n
  have hnn : rsBand n n = choose (2 * n) n := by
    have hne : n ≠ 0 := by omega
    simp only [rsBand, hne, ↓reduceIte]
    have h2n : n + n = 2 * n := by omega
    rw [h2n]
    have hstep : n = (n - 1) + 1 := by omega
    conv => lhs; lhs; rw [hstep]
    simp only [binomPrefix]
    rw [← hstep]
    omega
  have hnm1 : rsBand n (n - 1) = choose (2 * n) n := by
    have hrec := rogers_shephard_band_recurrence n (n - 1) (by omega)
    have h1 : n - 1 + 1 = n := by omega
    rw [h1, hnn] at hrec
    have hmid : 2 * choose (n + (n - 1)) (n - 1) = choose (2 * n) n := by
      have hpas : choose (2 * n) n = choose (n + (n - 1)) (n - 1) + choose (n + (n - 1)) n := by
        cases n with
        | zero => omega
        | succ m =>
          have h2m : 2 * (m + 1) = (m + 1 + m) + 1 := by omega
          have hsub : m + 1 - 1 = m := by omega
          rw [h2m, hsub]
          rfl
      have hsym := choose_sym (n + (n - 1)) (n - 1) (by omega)
      have hsub : n + (n - 1) - (n - 1) = n := by omega
      rw [hsub] at hsym
      omega
    omega
  have hmono : ∀ k, k + 1 < n → rsBand n k < rsBand n (k + 1) := by
    intro k hk
    have hrec := rogers_shephard_band_recurrence n k (by omega)
    have hbig : 2 * choose (n + k) k < rsBand n k := by
      cases k with
      | zero =>
        rw [h0, Nat.add_zero, binom_pascal_sym.1 n]
        have h2pow : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
        have : 2 ^ 2 = 4 := by decide
        omega
      | succ k' =>
        have hne : k' + 1 ≠ 0 := by omega
        have hsubk : k' + 1 - 1 = k' := by omega
        simp only [rsBand, hne, ↓reduceIte, hsubk]
        have hsym := choose_sym (n + (k' + 1)) (k' + 1) (by omega)
        have hsub : n + (k' + 1) - (k' + 1) = n := by omega
        rw [hsub] at hsym
        have hstep_n : n = (n - 1) + 1 := by omega
        have hpre_n : binomPrefix (n + (k' + 1)) n = binomPrefix (n + (k' + 1)) (n - 1) + choose (n + (k' + 1)) n := by
          conv => lhs; rw [hstep_n]
          simp only [binomPrefix]
          rw [← hstep_n]
        have hm1 : binomPrefix (n + (k' + 1)) (k' + 2) ≤ binomPrefix (n + (k' + 1)) (n - 1) :=
          binomPrefix_mono (n + (k' + 1)) (k' + 2) (n - 1) (by omega)
        have hpre2 : binomPrefix (n + (k' + 1)) (k' + 2)
                       = binomPrefix (n + (k' + 1)) k'
                         + choose (n + (k' + 1)) (k' + 1)
                         + choose (n + (k' + 1)) (k' + 2) := by
          simp only [binomPrefix]
        have hpos_mid := choose_pos (n + (k' + 1)) (k' + 2) (by omega)
        omega
    omega
  exact ⟨h0, hnn, hnm1, hmono⟩
