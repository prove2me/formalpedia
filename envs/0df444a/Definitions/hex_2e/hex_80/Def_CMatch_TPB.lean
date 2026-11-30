-- Prove2me | Definitions.hex_2e.hex_80.Def_CMatch_TPB
-- name    : CMatch_TPB
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T13:39:22.720357+00:00
-- url     : https://prove2.me/theorems/2e80b7e2-955a-5c57-a7d5-6ebb12e1fb97
-- title:
--   Catalytic matching: layout and width bounds
-- statement:
--   Polynomial bounds on the layout constants, catalyst length, word width and costs used by the top level. It is one unit of the machine-checked proof that maximum matching is in catalytic logspace with polynomial time (main theorem `maximum_matching_in_clp`). The proof works in a register language L1, which is compiled to the platform's catalytic Turing machine model. The algorithm combines compress-or-compute over catalyst blocks, Geelen's local search for maximum-rank evaluations of the Tutte matrix, and isolation via a threshold test on weighted determinants, all evaluated by a catalytic Berkowitz engine working modulo $2^K$.
-- source:
--   Agarwala–Mertz, Maximum Matching and Related Problems in Catalytic Logspace (mission resources), §3; implementation of the catalytic algorithm

import Definitions.hex_66.hex_3f.Def_CMatch_IF

section
namespace CatalyticMatching.Impl
section
variable {m : ℕ}
theorem bmul {a b i j k : ℕ} (ha : a ≤ m ^ i) (hb : b ≤ m ^ j) (hk : i + j = k := by norm_num) :
    a * b ≤ m ^ k := by
  subst hk; rw [pow_add]; exact Nat.mul_le_mul ha hb
theorem badd (hm : 2 ≤ m) {a b i k : ℕ} (ha : a ≤ m ^ i) (hb : b ≤ m ^ i) (hk : i + 1 = k := by norm_num) :
    a + b ≤ m ^ k := by
  subst hk; rw [pow_succ]; nlinarith
theorem bmono (hm : 1 ≤ m) {a i j : ℕ} (ha : a ≤ m ^ i) (hij : i ≤ j) : a ≤ m ^ j :=
  ha.trans (Nat.pow_le_pow_right hm hij)
theorem bpow {a i k j : ℕ} (ha : a ≤ m ^ i) (hj : i * k = j := by norm_num) : a ^ k ≤ m ^ j := by
  subst hj; rw [pow_mul]; exact Nat.pow_le_pow_left ha k
end
theorem layout_bounds (n : ℕ) (hn : 1 ≤ n) :
    2 ^ gB n ≤ (n + 2) ^ 40 ∧ gK n ≤ (n + 2) ^ 57 ∧ gU n ≤ (n + 2) ^ 72 := by
  set m := n + 2 with hmdef
  have hm3 : 3 ≤ m := by omega
  have hm2 : 2 ≤ m := by omega
  have hm1 : 1 ≤ m := by omega
  have c2 : 2 ≤ m ^ 1 := by simpa using hm2
  have c3 : 3 ≤ m ^ 1 := by simpa using hm3
  have c4 : 4 ≤ m ^ 2 := by nlinarith
  have c8 : 8 ≤ m ^ 3 := by have : 9 ≤ m ^ 2 := by nlinarith
                            nlinarith [pow_succ m 2]
  have c64 : 64 ≤ m ^ 4 := by have : 9 ≤ m ^ 2 := by nlinarith
                              nlinarith [pow_succ m 3, pow_succ m 2]
  have one_le : ∀ k, 1 ≤ m ^ k := fun k => Nat.one_le_pow _ _ (by omega)
  set V := 4 * n * n + 4 * n + 4 with hV
  have hV4 : V ≤ m ^ 4 := by
    have : m ^ 4 = m * m * (m * m) := by ring
    rw [this]; nlinarith
  have hVpos : V ≠ 0 := by omega
  have hP : 2 ^ gLg n ≤ m ^ 5 := by
    have h1 : 2 ^ gLg n ≤ 2 * V := by
      show 2 ^ (Nat.log 2 V + 1) ≤ 2 * V
      rw [pow_succ]
      have := Nat.pow_log_le_self 2 hVpos
      omega
    have h5 : V + V ≤ m ^ 5 := badd hm2 hV4 hV4
    omega
  have hlg : gLg n ≤ m ^ 5 := (Nat.lt_two_pow_self).le.trans hP
  have hb : gB n ≤ m ^ 8 := by
    show 8 * gLg n ≤ m ^ 8
    exact bmul c8 hlg
  have h2b : 2 ^ gB n ≤ m ^ 40 := by
    unfold gB; rw [mul_comm, pow_mul]
    have := Nat.pow_le_pow_left hP 8
    simpa [← pow_mul] using this
  have hN2 : gN2 n ≤ m ^ 2 := by
    show 2 * n ≤ m ^ 2
    have : n ≤ m ^ 1 := by simp; omega
    rw [two_mul]; exact badd hm2 this this
  have hs : gs n ≤ m ^ 12 := by
    show gN2 n * (gLg n + gB n) + 2 ≤ m ^ 12
    have h1 : gLg n + gB n ≤ m ^ 9 := badd hm2 (bmono hm1 hlg (by norm_num)) hb
    have h2 : gN2 n * (gLg n + gB n) ≤ m ^ 11 := bmul hN2 h1
    exact badd hm2 h2 (bmono hm1 c2 (by norm_num))
  have hK : gK n ≤ m ^ 57 := by
    show (gN2 n * (gLg n + 2 * gB n) + 2) + (gs n * (gN2 n * 2 ^ gB n + 1) + 1) ≤ m ^ 57
    have h2b' : 2 * gB n ≤ m ^ 9 := by rw [two_mul]; exact badd hm2 hb hb
    have h1 : gLg n + 2 * gB n ≤ m ^ 10 := badd hm2 (bmono hm1 hlg (by norm_num)) h2b'
    have hK1 : gN2 n * (gLg n + 2 * gB n) + 2 ≤ m ^ 13 :=
      badd hm2 (bmul (k := 12) hN2 h1) (bmono hm1 c2 (by norm_num))
    have h3 : gN2 n * 2 ^ gB n + 1 ≤ m ^ 43 :=
      badd hm2 (bmul (k := 42) hN2 h2b) (one_le 42)
    have hK2 : gs n * (gN2 n * 2 ^ gB n + 1) + 1 ≤ m ^ 56 :=
      badd hm2 (bmul (k := 55) hs h3) (one_le 55)
    exact badd hm2 (bmono hm1 hK1 (by norm_num)) hK2
  refine ⟨h2b, hK, ?_⟩
  show 4 * (gS n * gBS n) + 64 * (gN2 n + 3) ^ 3 * (gK n + 1) ≤ m ^ 72
  have hS : gS n ≤ m ^ 4 := by show gN2 n * gN2 n ≤ m ^ 4; exact bmul hN2 hN2
  have hBS : gBS n ≤ m ^ 12 := by show gS n * gB n ≤ m ^ 12; exact bmul hS hb
  have hEB : 4 * (gS n * gBS n) ≤ m ^ 18 := bmul c4 (bmul (k := 16) hS hBS)
  have h3 : gN2 n + 3 ≤ m ^ 3 := badd hm2 hN2 (bmono hm1 c3 (by norm_num))
  have hE : 64 * (gN2 n + 3) ^ 3 * (gK n + 1) ≤ m ^ 71 :=
    bmul (i := 13) (bmul c64 (bpow (k := 3) (j := 9) h3)) (badd (k := 58) hm2 hK (one_le 57))
  exact badd hm2 (bmono hm1 hEB (by norm_num)) hE
theorem width_bounds (n : ℕ) (hn : 1 ≤ n) :
    let L := n + 1 + n * n
    let X := L + 2
    let w := 593 * (Nat.log 2 X + 1)
    gU n ≤ X ^ 72 ∧ WideOK n (X ^ 72) w ∧
      ∀ k, pc n L (X ^ 72) w k ≤ X ^ (80 * k) := by
  intro L X w
  obtain ⟨h2b, hK, hU⟩ := layout_bounds n hn
  have hX5 : 5 ≤ X := by
    have : 1 ≤ n * n := Nat.one_le_iff_ne_zero.2 (by positivity)
    simp only [X, L]; omega
  have hX1 : 1 ≤ X := by omega
  have hmX : n + 2 ≤ X := by simp only [X, L]; nlinarith
  have hmono : ∀ i j, i ≤ j → (n + 2) ^ i ≤ X ^ j := fun i j hij =>
    (Nat.pow_le_pow_left hmX i).trans (Nat.pow_le_pow_right hX1 hij)
  have hb72 : 2 ^ gB n ≤ X ^ 72 := h2b.trans (hmono 40 72 (by norm_num))
  have hK72 : gK n ≤ X ^ 72 := hK.trans (hmono 57 72 (by norm_num))
  have h16 : 16 ≤ X ^ 72 := by
    have : 16 ≤ X ^ 2 := by nlinarith
    exact this.trans (Nat.pow_le_pow_right hX1 (by norm_num))
  have hlog : Nat.log 2 X + 1 ≤ X := Nat.log_lt_self 2 (by omega)
  refine ⟨hU.trans (hmono 72 72 le_rfl), ?_, ?_⟩
  · unfold WideOK
    have hsum : 2 ^ gB n + X ^ 72 + gK n + 16 ≤ X ^ 74 := by
      have : X ^ 74 = X ^ 2 * X ^ 72 := by ring
      have h4 : 4 ≤ X ^ 2 := by nlinarith
      rw [this]; nlinarith
    have h1 : (2 ^ gB n + X ^ 72 + gK n + 16) ^ 8 ≤ X ^ 592 := by
      have := Nat.pow_le_pow_left hsum 8; rw [← pow_mul] at this; exact this
    have h2 : X ^ 592 < X ^ 593 := Nat.pow_lt_pow_right (by omega) (by norm_num)
    have h3 : X ^ 593 < 2 ^ w := by
      simp only [w]; rw [mul_comm, pow_mul]
      exact Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by norm_num) X) (by norm_num)
    omega
  · intro k
    unfold pc
    have hbase : 2 ^ gB n + L + X ^ 72 + gK n + w + 16 ≤ X ^ 80 := by
      have hX72 : X ≤ X ^ 72 := by
        calc X = X ^ 1 := (pow_one X).symm
          _ ≤ X ^ 72 := Nat.pow_le_pow_right hX1 (by norm_num)
      have hL : L ≤ X ^ 72 := by
        have : L ≤ X := by simp only [X]; omega
        exact this.trans hX72
      have hw : w ≤ 593 * X ^ 72 := by
        have : w ≤ 593 * X := by simp only [w]; omega
        exact this.trans (Nat.mul_le_mul_left _ hX72)
      have h8 : 625 ≤ X ^ 8 := by
        have : 625 ≤ X ^ 4 := by
          have : (5:ℕ) ^ 4 ≤ X ^ 4 := Nat.pow_le_pow_left hX5 4
          simpa using this
        exact this.trans (Nat.pow_le_pow_right hX1 (by norm_num))
      have : X ^ 80 = X ^ 8 * X ^ 72 := by ring
      rw [this]; nlinarith
    have := Nat.pow_le_pow_left hbase k
    rwa [← pow_mul] at this
end CatalyticMatching.Impl
end


