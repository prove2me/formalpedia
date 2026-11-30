-- Prove2me | Definitions.hex_e2.hex_cb.Def_MAH_D_L52Par
-- name    : MAH_D_L52Par
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T16:19:34.384311+00:00
-- url     : https://prove2.me/theorems/e2cbeca9-6a26-486a-b846-156b466df24c
-- title:
--   Supporting development: L52Par
-- statement:
--   Supporting development `L52Par` for the formalization of Hoza, *Multi-Access Randomness Saves Space, Even for Halting Algorithms* (STOC 2027 submission #92): definitions together with their verified lemmas, packaged as one sorry-free module so that the main proofs stay within the verification time limit.
--
--   **Formalization Note** This module is infrastructure (register and tree programs, their compilation to the three-tape machine of Definition 2.1, and the probabilistic analysis of the random-tape stack of §5.2); it contains no unproved statements.
-- source:
--   Hoza, STOC 2027 submission #92, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/92.pdf

import Mathlib

namespace MultiAccessLogspace.Halting.Prog.L52

lemma par_two_pow_mul_eight_le (j : ℕ) : 2 ^ j * 8 ^ (6 * j) ≤ 9 ^ (6 * j) := by
  rw [pow_mul, pow_mul, ← mul_pow]
  exact Nat.pow_le_pow_left (by norm_num) j

lemma par_chernoff_step (J K : ℕ) (h : 6 * J ≤ K) : 2 ^ J * 8 ^ K ≤ 9 ^ K := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, pow_add, ← mul_assoc]
  exact Nat.mul_le_mul (par_two_pow_mul_eight_le J) (Nat.pow_le_pow_left (by norm_num) r)

lemma par_a_pow_bound (a c M : ℕ) (hM : M ≠ 0) :
    a ^ (c * Nat.log 2 M) ≤ M ^ (c * (Nat.log 2 a + 1)) := by
  have ha : a ≤ 2 ^ (Nat.log 2 a + 1) := (Nat.lt_pow_succ_log_self (by norm_num) a).le
  have hL : 2 ^ Nat.log 2 M ≤ M := Nat.pow_log_le_self 2 hM
  calc a ^ (c * Nat.log 2 M) ≤ (2 ^ (Nat.log 2 a + 1)) ^ (c * Nat.log 2 M) :=
        Nat.pow_le_pow_left ha _
    _ = (2 ^ Nat.log 2 M) ^ (c * (Nat.log 2 a + 1)) := by
        rw [← pow_mul, ← pow_mul]; ring_nf
    _ ≤ M ^ (c * (Nat.log 2 a + 1)) := Nat.pow_le_pow_left hL _

lemma par_two_pow_ge (s G : ℕ) (hs : s = 2 * (G + 1)) : G * (s + 1) ≤ 2 ^ s := by
  have h1 : G < 2 ^ G := Nat.lt_two_pow_self
  have h2 : 2 * (G + 1) ≤ 2 ^ (G + 1) := by rw [pow_succ]; omega
  have h3 : 2 ^ s = 2 ^ (G + 1) * 2 ^ (G + 1) := by rw [hs, ← pow_add]; ring_nf
  rw [h3]
  have h4 : s * s ≤ 2 ^ (G + 1) * 2 ^ (G + 1) := by
    rw [hs]; exact Nat.mul_le_mul h2 h2
  have h5 : G * (s + 1) ≤ s * s := by
    rw [hs]; nlinarith
  omega

lemma par_le_pow (N e : ℕ) (hN : 1 ≤ N) (k : ℕ) (hk : k ≤ e) : N ^ k ≤ N ^ e :=
  Nat.pow_le_pow_right hN hk

theorem params_exist (c C E a b : ℕ) :
    ∃ cB eB cD eD cK eK : ℕ, 2 ≤ cD ∧ 1 ≤ cB ∧ ∀ n : ℕ,
      20 * n + 60 + 2 * (c * Nat.log 2 (2 * n + 4)) + 2 * (C * (2 * n + 4) ^ E + 2) +
          a ^ (c * Nat.log 2 (2 * n + 4)) + b + (2 * n + 4) ^ E + (n + 2) ^ eK + C + c +
          8 * (cK * (n + 2) ^ eK) ≤ cB * (n + 2) ^ eB ∧
      1 + n * (C * (2 * n + 4) ^ E + 2 + 11) ≤ cD * (n + 2) ^ eD - 1 ∧
      20 * (cB * (n + 2) ^ eB + 2) ^ (cD * (n + 2) ^ eD - 1 + 1) * 2 ^ (2 * n + 3) *
          8 ^ (cK * (n + 2) ^ eK) ≤ 9 ^ (cK * (n + 2) ^ eK) := by
  obtain ⟨P, hP⟩ : ∃ x, x = c * (Nat.log 2 a + 1) := ⟨_, rfl⟩
  obtain ⟨cD, hcD⟩ : ∃ x, x = C * 2 ^ E + 15 := ⟨_, rfl⟩
  obtain ⟨cB, hcB⟩ : ∃ x, x = 100 + 5 * c + 2 * (C * 2 ^ E) + 2 ^ P + b + 2 ^ E + C :=
    ⟨_, rfl⟩
  obtain ⟨A0, hA0⟩ : ∃ x, x = cD * (cB + 2 * E + P + 5) + 7 := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ x, x = 6 * cD + 6 * A0 := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ x, x = 2 * (G + 1) := ⟨_, rfl⟩
  have hsG : G * (s + 1) ≤ 2 ^ s := par_two_pow_ge s G hs
  obtain ⟨eK, heK⟩ : ∃ x, x = E + 2 + s := ⟨_, rfl⟩
  obtain ⟨eB, heB⟩ : ∃ x, x = eK + E + P + 1 := ⟨_, rfl⟩
  have hcD2 : 2 ≤ cD := by rw [hcD]; linarith [Nat.zero_le (C * 2 ^ E)]
  have hcB1 : 1 ≤ cB := by
    rw [hcB]; linarith [Nat.zero_le (C * 2 ^ E), Nat.zero_le (2 ^ P), Nat.zero_le (2 ^ E)]
  refine ⟨cB, eB, cD, E + 1, 1, eK, hcD2, hcB1, fun n => ?_⟩
  have h2n : 2 * n + 4 = 2 * (n + 2) := by ring
  rw [h2n]
  obtain ⟨N, hNdef⟩ : ∃ x, x = n + 2 := ⟨_, rfl⟩
  rw [← hNdef]
  have hN : 2 ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have hmulE : (2 * N) ^ E = 2 ^ E * N ^ E := mul_pow 2 N E
  refine ⟨?_, ?_, ?_⟩
  · -- conjunct 1
    obtain ⟨X, hX⟩ : ∃ x, x = N ^ eB := ⟨_, rfl⟩
    have hX1 : N ≤ X := by
      rw [hX]; calc N = N ^ 1 := (pow_one N).symm
        _ ≤ N ^ eB := Nat.pow_le_pow_right hN1 (by omega)
    have hXpos : 1 ≤ X := by omega
    have hXE : N ^ E ≤ X := by rw [hX]; exact Nat.pow_le_pow_right hN1 (by omega)
    have hXP : N ^ P ≤ X := by rw [hX]; exact Nat.pow_le_pow_right hN1 (by omega)
    have hXK : N ^ eK ≤ X := by rw [hX]; exact Nat.pow_le_pow_right hN1 (by omega)
    have hlog : Nat.log 2 (2 * N) ≤ 2 * X := by
      have := Nat.log_le_self 2 (2 * N); omega
    have hclog : c * Nat.log 2 (2 * N) ≤ c * (2 * X) := Nat.mul_le_mul_left _ hlog
    have ha : a ^ (c * Nat.log 2 (2 * N)) ≤ 2 ^ P * X := by
      have h := par_a_pow_bound a c (2 * N) (by omega)
      rw [← hP, mul_pow] at h
      exact h.trans (Nat.mul_le_mul_left _ hXP)
    have hCE : C * (2 * N) ^ E ≤ C * 2 ^ E * X := by
      rw [hmulE, ← mul_assoc]; exact Nat.mul_le_mul_left _ hXE
    have hE : (2 * N) ^ E ≤ 2 ^ E * X := by
      rw [hmulE]; exact Nat.mul_le_mul_left _ hXE
    have hb : b ≤ b * X := Nat.le_mul_of_pos_right b hXpos
    have hC : C ≤ C * X := Nat.le_mul_of_pos_right C hXpos
    have hc : c ≤ c * X := Nat.le_mul_of_pos_right c hXpos
    have hexp : cB * X = 100 * X + 5 * (c * X) + 2 * (C * 2 ^ E * X) + 2 ^ P * X + b * X +
        2 ^ E * X + C * X := by rw [hcB]; ring
    have hcX : c * (2 * X) = 2 * (c * X) := by ring
    rw [← hX, hexp]
    omega
  · -- conjunct 2
    rw [hmulE]
    have hNE : N ≤ N ^ (E + 1) := by
      calc N = N ^ 1 := (pow_one N).symm
        _ ≤ N ^ (E + 1) := Nat.pow_le_pow_right hN1 (by omega)
    have h1 : n * (C * (2 ^ E * N ^ E)) ≤ C * 2 ^ E * N ^ (E + 1) := by
      have : n * (C * (2 ^ E * N ^ E)) ≤ N * (C * (2 ^ E * N ^ E)) :=
        Nat.mul_le_mul_right _ (by omega)
      calc n * (C * (2 ^ E * N ^ E)) ≤ N * (C * (2 ^ E * N ^ E)) := this
        _ = C * 2 ^ E * N ^ (E + 1) := by ring
    have h2 : cD * N ^ (E + 1) = C * 2 ^ E * N ^ (E + 1) + 15 * N ^ (E + 1) := by
      rw [hcD]; ring
    have h3 : n * (C * (2 ^ E * N ^ E) + 2 + 11) = n * (C * (2 ^ E * N ^ E)) + 13 * n := by
      ring
    rw [h2, h3]
    omega
  · -- conjunct 3
    rw [one_mul]
    obtain ⟨D, hD⟩ : ∃ x, x = cD * N ^ (E + 1) := ⟨_, rfl⟩
    rw [← hD]
    have hDpos : 1 ≤ D := by
      rw [hD]; exact Nat.mul_le_mul (show 1 ≤ cD by omega) (Nat.one_le_pow _ _ (show 0 < N by omega))
    rw [Nat.sub_add_cancel hDpos]
    obtain ⟨L, hL⟩ : ∃ x, x = cB + 2 + N * eB := ⟨_, rfl⟩
    have hB : cB * N ^ eB + 2 ≤ 2 ^ L := by
      have hX1 : 1 ≤ N ^ eB := Nat.one_le_pow _ _ (by omega)
      have hc2 : cB + 2 ≤ 2 ^ (cB + 2) := Nat.lt_two_pow_self.le
      have hNe : N ^ eB ≤ 2 ^ (N * eB) := by
        rw [pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      calc cB * N ^ eB + 2 ≤ (cB + 2) * N ^ eB := by nlinarith
        _ ≤ 2 ^ (cB + 2) * 2 ^ (N * eB) := Nat.mul_le_mul hc2 hNe
        _ = 2 ^ L := by rw [hL, ← pow_add]
    have hBD : (cB * N ^ eB + 2) ^ D ≤ 2 ^ (L * D) := by
      rw [pow_mul]; exact Nat.pow_le_pow_left hB _
    obtain ⟨K, hK⟩ : ∃ x, x = N ^ eK := ⟨_, rfl⟩
    rw [← hK]
    have hLHS : 20 * (cB * N ^ eB + 2) ^ D * 2 ^ (2 * n + 3) * 8 ^ K ≤
        2 ^ (5 + L * D + (2 * n + 3)) * 8 ^ K := by
      calc 20 * (cB * N ^ eB + 2) ^ D * 2 ^ (2 * n + 3) * 8 ^ K
          ≤ 2 ^ 5 * 2 ^ (L * D) * 2 ^ (2 * n + 3) * 8 ^ K :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by norm_num) hBD))
        _ = 2 ^ (5 + L * D + (2 * n + 3)) * 8 ^ K := by rw [← pow_add, ← pow_add]
    refine hLHS.trans (par_chernoff_step _ _ ?_)
    -- 6 * (5 + L * D + (2n+3)) ≤ N ^ eK
    obtain ⟨Y, hY⟩ : ∃ x, x = N ^ (E + 2) := ⟨_, rfl⟩
    have hY1 : N ^ (E + 1) ≤ Y := by rw [hY]; exact Nat.pow_le_pow_right hN1 (by omega)
    have hYN : N ≤ Y := by
      rw [hY]; calc N = N ^ 1 := (pow_one N).symm
        _ ≤ N ^ (E + 2) := Nat.pow_le_pow_right hN1 (by omega)
    have hNY : N * N ^ (E + 1) = Y := by rw [hY]; ring
    have hLD : L * D = (cB + 2) * cD * N ^ (E + 1) + eB * cD * (N * N ^ (E + 1)) := by
      rw [hL, hD]; ring
    have hLD2 : L * D ≤ (cB + 2) * cD * Y + eB * cD * Y := by
      rw [hLD, hNY]
      have := Nat.mul_le_mul_left ((cB + 2) * cD) hY1
      omega
    have hJ : 5 + L * D + (2 * n + 3) ≤ (cD * s + A0) * Y := by
      have hexp : (cD * s + A0) * Y = (cB + 2) * cD * Y + eB * cD * Y + 7 * Y := by
        rw [hA0, heB, heK]; ring
      rw [hexp]; omega
    have hA : 6 * (cD * s + A0) ≤ 2 ^ s := by
      have : 6 * (cD * s + A0) ≤ G * (s + 1) := by
        have e : (6 * cD + 6 * A0) * (s + 1) = 6 * (cD * s + A0) + (6 * cD + 6 * (A0 * s)) := by
          ring
        rw [hG, e]; omega
      omega
    have hNs : 2 ^ s ≤ N ^ s := Nat.pow_le_pow_left hN _
    have hKY : K = Y * N ^ s := by rw [hK, hY, heK, pow_add]
    rw [hKY]
    calc 6 * (5 + L * D + (2 * n + 3)) ≤ 6 * ((cD * s + A0) * Y) := by omega
      _ = (6 * (cD * s + A0)) * Y := by ring
      _ ≤ 2 ^ s * Y := Nat.mul_le_mul_right _ hA
      _ ≤ N ^ s * Y := Nat.mul_le_mul_right _ hNs
      _ = Y * N ^ s := by ring

end MultiAccessLogspace.Halting.Prog.L52


