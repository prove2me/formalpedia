-- Prove2me | Definitions.hex_d5.hex_35.Def_CS494X_P2b
-- name    : CS494X_P2b
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T16:38:45.072599+00:00
-- url     : https://prove2.me/theorems/d5350a1b-93e1-5e29-8caf-ab7d07e88654
-- title:
--   Catalytic sorting machine library, part P2b
-- statement:
--   Part of the machine-checked library behind the fast catalytic sorting algorithm (Corollary 1.3 / Corollary 3.3 of the source).
--
--   The library builds the algorithm on the source's three-index-tape catalytic machine model in layers:
--
--   1. a structured-code compiler with exact step counts;
--   2. a word machine with $112$ words of $W$ bits, whose word operations cost $O(W+S)$ machine steps, together with block moves of $W$ bits between the input or catalytic tape and a word;
--   3. a generic SIMD evaluator for layered vector circuits of symmetric gates, based on Cook's register recursion;
--   4. a sorting vector circuit made of a recursive columnsort network and a constant-depth comparator;
--   5. a clean-memory sorting routine for very long keys.
--
--   This unit contains definitions and supporting lemmas only. The final theorem imports the last unit of the chain.
-- source:
--   Morrison Orozco, Sheffield, Williams, Computing faster with a full memory, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/494.pdf, Section 3.3 (Corollary 1.3 / 3.3, fast catalytic sorting)

import Definitions.hex_07.hex_69.Def_CS494X_P1b
import Definitions.hex_cf.hex_b7.Def_CS494X_A3

section
set_option autoImplicit false
namespace CS494S.PN
open CS494S.Sort
def fexp (n : ℕ) : ℕ := 23 * 4 ^ Kof n + 2 * c0of n + 9 * Nat.log 2 (uu n) + 12
theorem u8_le (n : ℕ) : uu n ^ 9 ≤ 2 ^ (9 * Nat.log 2 (uu n) + 9) := by
  have h : uu n < 2 ^ (Nat.log 2 (uu n) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  calc uu n ^ 9 ≤ (2 ^ (Nat.log 2 (uu n) + 1)) ^ 9 := Nat.pow_le_pow_left h.le 9
    _ = 2 ^ (9 * Nat.log 2 (uu n) + 9) := by rw [← pow_mul]; ring_nf
theorem four_K_u (n : ℕ) : 4 ^ Kof n + 1 ≤ uu n := by have := four_K_le n; unfold uu; omega
theorem hF_of (n : ℕ) (hn : 0 < n) :
    2 ^ (19 * 4 ^ Kof n + 1 + 2) * 2 ^ Net.cs (c0of n) (Kof n) * (2 ^ c0of n * 2 ^ c0of n) *
      uu n ^ 9 ≤ n * 2 ^ fexp n := by
  calc 2 ^ (19 * 4 ^ Kof n + 1 + 2) * 2 ^ Net.cs (c0of n) (Kof n) * (2 ^ c0of n * 2 ^ c0of n) *
        uu n ^ 9
      ≤ 2 ^ (19 * 4 ^ Kof n + 1 + 2) * (n * 2 ^ (4 * 4 ^ Kof n)) * (2 ^ c0of n * 2 ^ c0of n) *
          2 ^ (9 * Nat.log 2 (uu n) + 9) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (N_le n hn))) (u8_le n)
    _ = n * 2 ^ fexp n := by
        unfold fexp
        ring
theorem one_le_F (n : ℕ) : 1 ≤ 2 ^ fexp n := Nat.one_le_two_pow
theorem uk_le (n : ℕ) (hn : 0 < n) (k : ℕ) (hk : k ≤ 9) : uu n ^ k ≤ n * 2 ^ fexp n := by
  have h := hF_of n hn
  have h1 : uu n ^ k ≤ uu n ^ 9 := Nat.pow_le_pow_right (by unfold uu; omega) hk
  have h2 : 0 < 2 ^ (19 * 4 ^ Kof n + 1 + 2) * 2 ^ Net.cs (c0of n) (Kof n) *
      (2 ^ c0of n * 2 ^ c0of n) := by positivity
  calc uu n ^ k ≤ uu n ^ 9 := h1
    _ ≤ 2 ^ (19 * 4 ^ Kof n + 1 + 2) * 2 ^ Net.cs (c0of n) (Kof n) * (2 ^ c0of n * 2 ^ c0of n) *
        uu n ^ 9 := Nat.le_mul_of_pos_left _ h2
    _ ≤ n * 2 ^ fexp n := h
theorem E_le (n b : ℕ) :
    (prmOf n b).E + 1 ≤ 2 ^ Net.cs (c0of n) (Kof n) * 2 ^ c0of n *
      (256 * 2 ^ lxof n b + 64 * (2 ^ lqof n b * 2 ^ lqof n b) + 64 * Wof n b * Wof n b +
        256 * 2 ^ c0of n + 1) := by
  have hc : (prmOf n b).c0 ≤ (prmOf n b).lN := c0_le_lN n
  have hsz := (prmOf n b).sz_eq hc
  have hsz' : (prmOf n b).sz = 32 * (2 ^ Net.cs (c0of n) (Kof n) * 2 ^ c0of n) * 2 ^ lxof n b := by
    rw [hsz]
    show 2 ^ (Net.cs (c0of n) (Kof n) + c0of n + 5 + lxof n b) = _
    rw [pow_add, pow_add, pow_add]; ring
  have hNg : 0 < 2 ^ Net.cs (c0of n) (Kof n) * 2 ^ c0of n := by positivity
  unfold Prm.E
  rw [hsz']
  show 8 * (32 * (2 ^ Net.cs (c0of n) (Kof n) * 2 ^ c0of n) * 2 ^ lxof n b) +
      64 * 2 ^ Net.cs (c0of n) (Kof n) * 2 ^ c0of n *
        (2 ^ lqof n b * 2 ^ lqof n b + Wof n b * Wof n b + 4 * 2 ^ c0of n) + 1 ≤ _
  nlinarith [hNg]
end CS494S.PN
end

section
set_option autoImplicit false
namespace CS494S.PN
open CS494S.Sort
theorem uk_F (n : ℕ) (k : ℕ) (hk : k ≤ 9) : uu n ^ k ≤ 2 ^ fexp n := by
  calc uu n ^ k ≤ uu n ^ 9 := Nat.pow_le_pow_right (by unfold uu; omega) hk
    _ ≤ 2 ^ (9 * Nat.log 2 (uu n) + 9) := u8_le n
    _ ≤ 2 ^ fexp n := Nat.pow_le_pow_right (by norm_num) (by unfold fexp; omega)
theorem S3_le (n : ℕ) : Sof n + 3 ≤ 32 * uu n := by
  have := four_K_u n; unfold Sof; omega
theorem common_le (n b : ℕ) (hn : 0 < n) (hb : 0 < b) :
    initCost WC (Lof n b) + 100 * opCost (Wof n b) (Sof n) * (Lof n b + 4) +
      1000 * opCost (Wof n b) (Sof n) * (Wof n b + 1) + 1000 ≤ 10 ^ 14 * b * (n * 2 ^ fexp n) := by
  have h := commonAbs (Wof n b) (Lof n b) (Sof n) (uu n) b rfl (by unfold Lof; omega) hb
    (Wcube n b hn hb) (S3_le n)
  have h4 := uk_le n hn 4 (by norm_num)
  unfold initCost WC opCost
  calc _ ≤ 10 ^ 14 * (uu n ^ 4 * b) := h
    _ = 10 ^ 14 * b * uu n ^ 4 := by ring
    _ ≤ 10 ^ 14 * b * (n * 2 ^ fexp n) := Nat.mul_le_mul_left _ h4
theorem costL_le (n b : ℕ) (hn : 0 < n) (hb : 0 < b) :
    1000 * (n + 1) * (Nat.log 2 (n + 1) + 3) * (b / Wof n b + Wof n b + 2) *
      opCost (Wof n b) (Sof n) ≤ 10 ^ 15 * b * (n * 2 ^ fexp n) := by
  have hl : Nat.log 2 (n + 1) + 3 ≤ 2 * uu n := by
    have h1 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have h2 : n + 1 < 2 ^ (Nat.log 2 n + 2) := by rw [pow_succ]; omega
    have h3 : Nat.log 2 (n + 1) < Nat.log 2 n + 2 := Nat.log_lt_of_lt_pow (by omega) h2
    show _ ≤ 2 * (Nat.log 2 n + 2); omega
  have h := costLAbs (Wof n b) (Sof n) n (Nat.log 2 (n + 1)) (uu n) b
    (by have := W_ge n b; omega) hb hn hl (Wcube n b hn hb) (S3_le n)
  have h5 := uk_F n 5 (by norm_num)
  unfold opCost
  calc _ ≤ 10 ^ 15 * b * (n * uu n ^ 5) := h
    _ ≤ 10 ^ 15 * b * (n * 2 ^ fexp n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h5)
theorem Q2_le (n b : ℕ) (hb : 0 < b) : 2 ^ lqof n b * 2 ^ lqof n b ≤ 2 * b := by
  have h := lq_min n b
  have hW := W_ge n b
  by_contra hc
  push Not at hc
  have h1 : (2 * b + 1) * Wof n b ≤ 2 ^ lqof n b * 2 ^ lqof n b * Wof n b :=
    Nat.mul_le_mul_right _ hc
  have h2 : 16 * b ≤ b * Wof n b := by
    have := Nat.mul_le_mul_left b hW; rw [Nat.mul_comm] at this; linarith
  have e : (2 * b + 1) * Wof n b = 2 * (b * Wof n b) + Wof n b := by ring
  omega
theorem costC_le (n b : ℕ) (hn : 0 < n) (hb : 0 < b) (hreg : ¬ regL n (Wof n b)) :
    cSetupC n b + evalCost (prmOf n b).W (Sof n) (prmOf n b).depth (prmOf n b).kap (prmOf n b).E
      (cDof n b) ≤ (10 ^ 17 + 2 * 10 ^ 27) * b * (n * 2 ^ fexp n) := by
  have hU := Wcube n b hn hb
  have hS := S3_le n
  have hK := K_le n
  have hlw := logW_regC n b hn hreg
  have hW16 := W_ge n b
  have hset : cSetupC n b ≤ 10 ^ 17 * b * (n * 2 ^ fexp n) := by
    have h := setupAbs (Wof n b) (Sof n) (Kof n) (Nat.log 2 n) (uu n) b
      (by show _ ≤ Nat.log 2 n + 2; omega) (by show _ ≤ 3 * (Nat.log 2 n + 2); omega) hU hS
    have h6 := uk_le n hn 6 (by norm_num)
    unfold cSetupC opCost
    calc _ ≤ 10 ^ 17 * (uu n ^ 6 * b) := h
      _ = 10 ^ 17 * b * uu n ^ 6 := by ring
      _ ≤ 10 ^ 17 * b * (n * 2 ^ fexp n) := Nat.mul_le_mul_left _ h6
  have hX : 2 ^ lxof n b ≤ 2 ^ lqof n b * 2 ^ lqof n b + 2 * Wof n b :=
    le_trans (X_le n b) (Nat.add_le_add_left (MW_le _ (by omega)) _)
  have hk : (max 2 (Nat.log 2 (Wof n b) + 1) + 1) * (Nat.log 2 (Wof n b) + 1) ^ 2 ≤
      36 * uu n ^ 3 := by
    have a1 : max 2 (Nat.log 2 (Wof n b) + 1) + 1 ≤ 4 * uu n := by
      have := kap_le (Wof n b); show _ ≤ 4 * (Nat.log 2 n + 2); unfold uu at hlw; omega
    have a2 : (Nat.log 2 (Wof n b) + 1) ^ 2 ≤ (3 * uu n) ^ 2 := Nat.pow_le_pow_left hlw 2
    calc _ ≤ 4 * uu n * (3 * uu n) ^ 2 := Nat.mul_le_mul a1 a2
      _ = 36 * uu n ^ 3 := by ring
  have hT : Nat.log 2 n + Nat.log 2 (Wof n b) + 8 ≤ 9 * uu n := by
    unfold uu at hlw ⊢; omega
  have hD : 19 * 4 ^ Kof n + 1 + 1 ≤ 21 * uu n := by have := four_K_u n; omega
  have hF := hF_of n hn
  have hev := evalAbs (Wof n b) (Sof n) (19 * 4 ^ Kof n + 1) (max 2 (Nat.log 2 (Wof n b) + 1))
    (prmOf n b).E (Kof n) (Nat.log 2 n + Nat.log 2 (Wof n b) + 8) (Nat.log 2 (Wof n b))
    (2 ^ Net.cs (c0of n) (Kof n)) (2 ^ c0of n) (2 ^ lxof n b) (2 ^ lqof n b * 2 ^ lqof n b)
    (uu n) b n (2 ^ fexp n) (E_le n b) hX (lq_min n b) (by omega) Nat.one_le_two_pow hb hU
    (by show _ ≤ Nat.log 2 n + 2; omega) hT hk hD hS hF
  have hev' : evalCost (prmOf n b).W (Sof n) (prmOf n b).depth (prmOf n b).kap (prmOf n b).E
      (cDof n b) ≤ 2 * 10 ^ 27 * b * (n * 2 ^ fexp n) := by
    have hdep : (prmOf n b).depth = 19 * 4 ^ Kof n + 1 := rfl
    have hkap : (prmOf n b).kap = max 2 (Nat.log 2 (Wof n b) + 1) := rfl
    have hW : (prmOf n b).W = Wof n b := rfl
    rw [hdep, hkap, hW]
    unfold evalCost cDof opCost
    exact hev
  calc _ ≤ 10 ^ 17 * b * (n * 2 ^ fexp n) + 2 * 10 ^ 27 * b * (n * 2 ^ fexp n) :=
        Nat.add_le_add hset hev'
    _ = (10 ^ 17 + 2 * 10 ^ 27) * b * (n * 2 ^ fexp n) := by ring
end CS494S.PN
end

section
set_option autoImplicit false
namespace CS494S.PN
open CS494S.Sort
theorem capAbs (MW W κ X Q2 g N D b lam nb P : ℕ) (hl : 1 ≤ lam) (hb : 1 ≤ b) (hg : 1 ≤ g)
    (hN : 1 ≤ N) (hMW : MW ≤ 64 * lam) (hκ : κ ≤ 33 * lam) (hX : X ≤ 66 * lam * b)
    (hQ : Q2 ≤ 2 * b) (hW : W ≤ 32 * lam) (hP : (D + 1) * N * (g * g) ≤ P) (hnb : nb ≤ b * P) :
    nb + (MW * (16 * κ * (32 * (N * g) * X) * (D + 1) +
        (D + 1) * (4 * (32 * (N * g) * X) + N * g * (X * MW + 8 * Q2 + MW * MW + 2 * g))) +
        8 * W) ≤ 10 ^ 9 * b * P * lam ^ 3 := by
  set Z := lam ^ 2 * b with hZ
  have hZ1 : 1 ≤ Z := Nat.mul_le_mul (Nat.one_le_pow _ _ hl) hb
  have hlZ : lam * b ≤ Z := by
    rw [hZ]; exact Nat.mul_le_mul_right _ (by nlinarith)
  have t1 : κ * X ≤ 2178 * Z := by
    calc κ * X ≤ (33 * lam) * (66 * lam * b) := Nat.mul_le_mul hκ hX
      _ = 2178 * Z := by rw [hZ]; ring
  have t2 : X ≤ 66 * Z := by
    calc X ≤ 66 * lam * b := hX
      _ = 66 * (lam * b) := by ring
      _ ≤ 66 * Z := Nat.mul_le_mul_left _ hlZ
  have t3 : X * MW ≤ 4224 * Z := by
    calc X * MW ≤ (66 * lam * b) * (64 * lam) := Nat.mul_le_mul hX hMW
      _ = 4224 * Z := by rw [hZ]; ring
  have t4 : Q2 ≤ 2 * Z := by
    have : b ≤ Z := by rw [hZ]; exact Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ hl)
    omega
  have t5 : MW * MW ≤ 4096 * Z := by
    calc MW * MW ≤ (64 * lam) * (64 * lam) := Nat.mul_le_mul hMW hMW
      _ = 4096 * (lam ^ 2 * 1) := by ring
      _ ≤ 4096 * Z := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hb)
  have hgZ : Z ≤ g * Z := Nat.le_mul_of_pos_left _ hg
  have hgZ' : g ≤ g * Z := Nat.le_mul_of_pos_right _ hZ1
  have hin : 512 * (κ * X) + 128 * X + X * MW + 8 * Q2 + MW * MW + 2 * g ≤
      1131922 * (g * Z) := by omega
  have e1 : MW * (16 * κ * (32 * (N * g) * X) * (D + 1) +
        (D + 1) * (4 * (32 * (N * g) * X) + N * g * (X * MW + 8 * Q2 + MW * MW + 2 * g))) =
      MW * ((D + 1) * N * g) *
        (512 * (κ * X) + 128 * X + X * MW + 8 * Q2 + MW * MW + 2 * g) := by ring
  have hP0 : 0 < (D + 1) * N * (g * g) := Nat.mul_pos (Nat.mul_pos (Nat.succ_pos D) hN) (Nat.mul_pos hg hg)
  have hP1 : 1 ≤ P := le_trans hP0 hP
  have hmain : MW * ((D + 1) * N * g) *
        (512 * (κ * X) + 128 * X + X * MW + 8 * Q2 + MW * MW + 2 * g) ≤
      72443008 * (b * P * lam ^ 3) := by
    calc _ ≤ (64 * lam) * ((D + 1) * N * g) * (1131922 * (g * Z)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ hMW) hin
      _ = 72443008 * (b * ((D + 1) * N * (g * g)) * lam ^ 3) := by rw [hZ]; ring
      _ ≤ 72443008 * (b * P * lam ^ 3) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hP))
  have hl3 : 1 ≤ lam ^ 3 := Nat.one_le_pow _ _ hl
  have hbP : 1 ≤ b * P := Nat.mul_le_mul hb hP1
  have q1 : b * P ≤ b * P * lam ^ 3 := Nat.le_mul_of_pos_right _ hl3
  have q2 : lam ≤ b * P * lam ^ 3 := by
    calc lam ≤ lam ^ 3 := by
          calc lam = lam ^ 1 := (pow_one lam).symm
            _ ≤ lam ^ 3 := Nat.pow_le_pow_right hl (by norm_num)
      _ ≤ b * P * lam ^ 3 := Nat.le_mul_of_pos_left _ hbP
  have e2 : 10 ^ 9 * b * P * lam ^ 3 = 10 ^ 9 * (b * P * lam ^ 3) := by ring
  rw [e1, e2]
  omega
theorem lam_ge (n b : ℕ) (hn : 0 < n) (hb : 0 < b) :
    1 ≤ Nat.log 2 (n * b + 1) := lam_pos n b hn hb
theorem capC_le (n b : ℕ) (hn : 0 < n) (hb : 0 < b) :
    capC n b ≤ 10 ^ 9 * b * (n * 2 ^ fexp n) * Nat.log 2 (n * b + 1) ^ 3 := by
  have hc : (prmOf n b).c0 ≤ (prmOf n b).lN := c0_le_lN n
  have hsz := (prmOf n b).sz_eq hc
  have hNP := (prmOf n b).NP_eq hc
  have hsz' : (prmOf n b).sz = 32 * (2 ^ Net.cs (c0of n) (Kof n) * 2 ^ c0of n) * 2 ^ lxof n b := by
    rw [hsz]
    show 2 ^ (Net.cs (c0of n) (Kof n) + c0of n + 5 + lxof n b) = _
    rw [pow_add, pow_add, pow_add]; ring
  have hLS : 2 ^ (prmOf n b).LS = 32 * (2 ^ Net.cs (c0of n) (Kof n) * 2 ^ c0of n) * 2 ^ lxof n b :=
    hsz.symm.trans hsz'
  have hNP' : (prmOf n b).NP = 2 ^ Net.cs (c0of n) (Kof n) * 2 ^ c0of n := hNP
  have hlam := lam_pos n b hn hb
  have hWl := W_le_lam n b hn hb
  have hW16 := W_ge n b
  have hQ := Q2_le n b hb
  have hMW : 2 ^ (Nat.log 2 (Wof n b) + 1) ≤ 64 * Nat.log 2 (n * b + 1) := by
    have := MW_le (Wof n b) (by omega); omega
  have hκ : max 2 (Nat.log 2 (Wof n b) + 1) ≤ 33 * Nat.log 2 (n * b + 1) := by
    have := logW_le_W (Wof n b); omega
  have hX : 2 ^ lxof n b ≤ 66 * Nat.log 2 (n * b + 1) * b := by
    have h1 := X_le n b
    have h2 := MW_le (Wof n b) (by omega)
    have h3 : b ≤ Nat.log 2 (n * b + 1) * b := Nat.le_mul_of_pos_left _ hlam
    have h4 : Nat.log 2 (n * b + 1) ≤ Nat.log 2 (n * b + 1) * b := Nat.le_mul_of_pos_right _ hb
    have e : 66 * Nat.log 2 (n * b + 1) * b = 66 * (Nat.log 2 (n * b + 1) * b) := by ring
    omega
  have hP : (19 * 4 ^ Kof n + 1 + 1) * 2 ^ Net.cs (c0of n) (Kof n) * (2 ^ c0of n * 2 ^ c0of n) ≤
      n * 2 ^ fexp n := by
    have hF := hF_of n hn
    have hD : 19 * 4 ^ Kof n + 1 + 1 ≤ 2 ^ (19 * 4 ^ Kof n + 1 + 2) := by
      have := Nat.lt_two_pow_self (n := 19 * 4 ^ Kof n + 1 + 2); omega
    have hu : 1 ≤ uu n ^ 9 := Nat.one_le_pow _ _ (by unfold uu; omega)
    calc _ ≤ 2 ^ (19 * 4 ^ Kof n + 1 + 2) * 2 ^ Net.cs (c0of n) (Kof n) *
          (2 ^ c0of n * 2 ^ c0of n) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hD)
      _ ≤ 2 ^ (19 * 4 ^ Kof n + 1 + 2) * 2 ^ Net.cs (c0of n) (Kof n) *
          (2 ^ c0of n * 2 ^ c0of n) * uu n ^ 9 := Nat.le_mul_of_pos_right _ hu
      _ ≤ n * 2 ^ fexp n := hF
  have hnb : n * b ≤ b * (n * 2 ^ fexp n) := by
    have : n ≤ n * 2 ^ fexp n := Nat.le_mul_of_pos_right _ Nat.one_le_two_pow
    calc n * b = b * n := Nat.mul_comm _ _
      _ ≤ b * (n * 2 ^ fexp n) := Nat.mul_le_mul_left _ this
  have h := capAbs (2 ^ (Nat.log 2 (Wof n b) + 1)) (Wof n b) (max 2 (Nat.log 2 (Wof n b) + 1))
    (2 ^ lxof n b) (2 ^ lqof n b * 2 ^ lqof n b) (2 ^ c0of n) (2 ^ Net.cs (c0of n) (Kof n))
    (19 * 4 ^ Kof n + 1) b (Nat.log 2 (n * b + 1)) (n * b) (n * 2 ^ fexp n) hlam hb
    Nat.one_le_two_pow Nat.one_le_two_pow hMW hκ hX hQ hWl hP hnb
  unfold capC baseOf evalSpace Prm.HP Prm.HPL
  dsimp only
  rw [hLS, hsz', hNP']
  exact h
theorem space_le (n b : ℕ) (hn : 0 < n) (hb : 0 < b) :
    peakBound (Wof n b) (Sof n) + 2 * Wof n b + 10 + mBound (Wof n b) (Sof n) ≤
      43000 * Nat.log 2 (n + b) := by
  have hmu : 1 ≤ Nat.log 2 (n + b) := Nat.log_pos (by norm_num) (by omega)
  have h4 := four_K_le n
  have hlog : Nat.log 2 n ≤ Nat.log 2 (n + b) := Nat.log_mono_right (by omega)
  have hl := Nat.log_le_self 2 (Wof n b + Sof n + 2)
  unfold peakBound mBound cAddr Wof Lof Sof at *
  omega
end CS494S.PN
end

section
set_option autoImplicit false
namespace CS494S.PN
open CS494S.Sort Filter Topology
theorem sixteen_K1 (n : ℕ) (hl : 1 ≤ Nat.log 2 n) : 16 ^ Kof n ≤ Nat.log 2 n := by
  unfold Kof
  have h1 : 2 ^ Nat.log 2 (Nat.log 2 n) ≤ Nat.log 2 n := Nat.pow_log_le_self 2 (by omega)
  have h2 : 16 ^ (Nat.log 2 (Nat.log 2 n) / 4) = 2 ^ (4 * (Nat.log 2 (Nat.log 2 n) / 4)) := by
    rw [pow_mul]; norm_num
  rw [h2]
  have h3 : 2 ^ (4 * (Nat.log 2 (Nat.log 2 n) / 4)) ≤ 2 ^ Nat.log 2 (Nat.log 2 n) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  omega
theorem five_K (n : ℕ) (hl : 1 ≤ Nat.log 2 n) : 5 ^ Kof n ≤ Nat.log 2 n :=
  le_trans (Nat.pow_le_pow_left (by norm_num) _) (sixteen_K1 n hl)
theorem log_uu (n : ℕ) (hl : 1 ≤ Nat.log 2 n) : Nat.log 2 (uu n) ≤ 4 * Kof n + 5 := by
  have h1 : Nat.log 2 n < 2 ^ (Nat.log 2 (Nat.log 2 n) + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num) _
  have h2 : uu n < 2 ^ (Nat.log 2 (Nat.log 2 n) + 3) := by
    have e : 2 ^ (Nat.log 2 (Nat.log 2 n) + 3) = 4 * 2 ^ (Nat.log 2 (Nat.log 2 n) + 1) := by
      rw [show Nat.log 2 (Nat.log 2 n) + 3 = 2 + (Nat.log 2 (Nat.log 2 n) + 1) by ring, pow_add]
      norm_num
    rw [e]; unfold uu; omega
  have h3 := Nat.log_lt_of_lt_pow (by unfold uu; omega) h2
  unfold Kof; omega
theorem c0_mul (n : ℕ) : c0of n * 5 ^ Kof n ≤ 4 * 5 ^ Kof n + 4 ^ Kof n * Nat.log 2 n := by
  have h := c0_bound n
  obtain ⟨m, hm⟩ : ∃ m, c0of n = m + 4 := ⟨c0of n - 4, by have := c0_ge n; omega⟩
  rw [hm] at h ⊢
  have e : m + 4 - 4 = m := by omega
  rw [e] at h
  have e2 : (m + 4) * 5 ^ Kof n = 5 ^ Kof n * m + 4 * 5 ^ Kof n := by ring
  omega
theorem fexp_mul (n : ℕ) (hl : 1 ≤ Nat.log 2 n) :
    fexp n * 5 ^ Kof n ≤ 90 * (Kof n + 1) * (4 ^ Kof n * Nat.log 2 n) := by
  set A := 4 ^ Kof n
  set B := 5 ^ Kof n
  set l := Nat.log 2 n
  set K := Kof n
  set P := A * l with hP
  have h5 : B ≤ l := five_K n hl
  have hA1 : 1 ≤ A := Nat.one_le_pow _ _ (by norm_num)
  have h1 : A * B ≤ P := Nat.mul_le_mul_left _ h5
  have hBP : B ≤ P := le_trans h5 (Nat.le_mul_of_pos_left _ hA1)
  have h2 : c0of n * B ≤ 4 * B + P := c0_mul n
  have h3 : Nat.log 2 (uu n) * B ≤ 4 * (K * B) + 5 * B :=
    calc Nat.log 2 (uu n) * B ≤ (4 * K + 5) * B := Nat.mul_le_mul_right B (log_uu n hl)
      _ = 4 * (K * B) + 5 * B := by ring
  have h4 : K * B ≤ K * P := Nat.mul_le_mul_left _ hBP
  have e1 : fexp n * B = 23 * (A * B) + 2 * (c0of n * B) + 9 * (Nat.log 2 (uu n) * B) + 12 * B := by
    unfold fexp; ring
  have e2 : 90 * (K + 1) * P = 90 * (K * P) + 90 * P := by ring
  rw [e1, e2]
  omega
noncomputable def epsP (n : ℕ) : ℝ := (fexp n : ℝ) / Real.logb 2 n
theorem epsP_nonneg (n : ℕ) : 0 ≤ epsP n := by
  unfold epsP
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  · exact div_nonneg (by positivity) (Real.logb_nonneg (by norm_num) (by exact_mod_cast h))
theorem natlog_le_logb (n : ℕ) (hn : 0 < n) : (Nat.log 2 n : ℝ) ≤ Real.logb 2 n := by
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast hn)]
  rw [Real.rpow_natCast]
  exact_mod_cast Nat.pow_log_le_self 2 (by omega)
theorem epsP_le (n : ℕ) (hl : 1 ≤ Nat.log 2 n) :
    epsP n ≤ 90 * ((Kof n : ℝ) + 1) * (4 / 5 : ℝ) ^ Kof n := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hl
    · exact h
  have hlR : (1 : ℝ) ≤ (Nat.log 2 n : ℝ) := by exact_mod_cast hl
  have hle := natlog_le_logb n hn
  have hN := fexp_mul n hl
  have hNR : (fexp n : ℝ) * (5 : ℝ) ^ Kof n ≤
      90 * ((Kof n : ℝ) + 1) * ((4 : ℝ) ^ Kof n * (Nat.log 2 n : ℝ)) := by exact_mod_cast hN
  have h5 : (0 : ℝ) < (5 : ℝ) ^ Kof n := by positivity
  unfold epsP
  calc (fexp n : ℝ) / Real.logb 2 n ≤ (fexp n : ℝ) / (Nat.log 2 n : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) (by linarith) hle
    _ ≤ 90 * ((Kof n : ℝ) + 1) * (4 / 5 : ℝ) ^ Kof n := by
        rw [div_le_iff₀ (by linarith), div_pow]
        have : 90 * ((Kof n : ℝ) + 1) * ((4 : ℝ) ^ Kof n / (5 : ℝ) ^ Kof n) * (Nat.log 2 n : ℝ) =
            90 * ((Kof n : ℝ) + 1) * ((4 : ℝ) ^ Kof n * (Nat.log 2 n : ℝ)) / (5 : ℝ) ^ Kof n := by
          field_simp
        rw [this, le_div_iff₀ h5]
        exact hNR
theorem Kof_tendsto : Tendsto Kof atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  refine ⟨2 ^ (2 ^ (4 * M)), fun n hn => ?_⟩
  have h1 : 2 ^ (4 * M) ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) hn
  have h2 : 4 * M ≤ Nat.log 2 (Nat.log 2 n) := Nat.le_log_of_pow_le (by norm_num) h1
  unfold Kof; omega
theorem gK_tendsto :
    Tendsto (fun K : ℕ => 90 * ((K : ℝ) + 1) * (4 / 5 : ℝ) ^ K) atTop (𝓝 0) := by
  have h1 : Tendsto (fun K : ℕ => (K : ℝ) ^ 1 * (4 / 5 : ℝ) ^ K) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 (by rw [abs_of_pos (by norm_num)]; norm_num)
  have h2 : Tendsto (fun K : ℕ => (4 / 5 : ℝ) ^ K) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h3 := (h1.add h2).const_mul 90
  simp only [pow_one, add_zero, mul_zero] at h3
  refine h3.congr (fun K => ?_)
  ring
theorem epsP_tendsto : Tendsto epsP atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (gK_tendsto.comp Kof_tendsto) (Eventually.of_forall epsP_nonneg) ?_
  rw [eventually_atTop]
  refine ⟨2, fun n hn => ?_⟩
  have hl : 1 ≤ Nat.log 2 n := Nat.log_pos (by norm_num) hn
  exact epsP_le n hl
theorem key_rpow (n : ℕ) (hn : 0 < n) :
    (n : ℝ) * 2 ^ fexp n ≤ 2 ^ fexp 1 * (n : ℝ) ^ (1 + epsP n) := by
  rcases Nat.lt_or_ge n 2 with h | h
  · have : n = 1 := by omega
    subst this
    simp
  · have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hL : 0 < Real.logb 2 (n : ℝ) :=
      Real.logb_pos (by norm_num) (by exact_mod_cast h)
    have hid : (n : ℝ) ^ epsP n = 2 ^ fexp n := by
      unfold epsP
      have e : (n : ℝ) ^ ((fexp n : ℝ) / Real.logb 2 n) =
          ((2 : ℝ) ^ Real.logb 2 (n : ℝ)) ^ ((fexp n : ℝ) / Real.logb 2 n) := by
        rw [Real.rpow_logb (by norm_num) (by norm_num) hnR]
      rw [e, ← Real.rpow_mul (by norm_num), mul_div_cancel₀ _ hL.ne', Real.rpow_natCast]
    rw [Real.rpow_add hnR, Real.rpow_one, hid]
    have : (1 : ℝ) ≤ 2 ^ fexp 1 := one_le_pow₀ (by norm_num)
    nlinarith [show (0 : ℝ) ≤ (n : ℝ) * 2 ^ fexp n by positivity]
end CS494S.PN
end

section
set_option autoImplicit false
namespace CS494S
open CatalyticSorting494.Sorting CS494S.Sort Filter Topology
def costL (n b : ℕ) : ℕ :=
  1000 * (n + 1) * (Nat.log 2 (n + 1) + 3) * (b / Wof n b + Wof n b + 2) * opCost (Wof n b) (Sof n)
def costC (n b : ℕ) : ℕ :=
  let p := prmOf n b
  cSetupC n b + evalCost p.W (Sof n) p.depth p.kap p.E (cDof n b)
def costAll (n b : ℕ) : ℕ :=
  initCost WC (Lof n b) + 100 * opCost (Wof n b) (Sof n) * (Lof n b + 4) +
    1000 * opCost (Wof n b) (Sof n) * (Wof n b + 1) + 1000 +
    (if regL n (Wof n b) then costL n b else costC n b)
def capAll (n b : ℕ) : ℕ := if regL n (Wof n b) then n * b else capC n b
def spaceAll (n b : ℕ) : ℕ :=
  peakBound (Wof n b) (Sof n) + 2 * Wof n b + 10 + mBound (Wof n b) (Sof n)
def Anum : ℕ := 10 ^ 28 * 2 ^ PN.fexp 1
def knum : ℕ := 3
noncomputable def epsOf : ℕ → ℝ := PN.epsP
theorem eps_tendsto : Tendsto epsOf atTop (𝓝 0) := PN.epsP_tendsto
theorem costAll_le (n b : ℕ) (hn : 0 < n) (hb : 0 < b) :
    costAll n b ≤ 10 ^ 28 * b * (n * 2 ^ PN.fexp n) := by
  have hc := PN.common_le n b hn hb
  unfold costAll
  split_ifs with h
  · have hL := PN.costL_le n b hn hb
    unfold costL
    nlinarith
  · have hC := PN.costC_le n b hn hb h
    unfold costC
    nlinarith
theorem capAll_le (n b : ℕ) (hn : 0 < n) (hb : 0 < b) :
    capAll n b ≤ 10 ^ 9 * b * (n * 2 ^ PN.fexp n) * Nat.log 2 (n * b + 1) ^ 3 := by
  unfold capAll
  split_ifs with h
  · have h1 : 1 ≤ 2 ^ PN.fexp n := Nat.one_le_two_pow
    have h2 : 1 ≤ Nat.log 2 (n * b + 1) ^ 3 := Nat.one_le_pow _ _ (PN.lam_pos n b hn hb)
    calc n * b = 1 * b * (n * 1) * 1 := by ring
      _ ≤ 10 ^ 9 * b * (n * 2 ^ PN.fexp n) * Nat.log 2 (n * b + 1) ^ 3 := by gcongr; norm_num
  · exact PN.capC_le n b hn hb
theorem Anum_cast : (Anum : ℝ) = 10 ^ 28 * 2 ^ PN.fexp 1 := by unfold Anum; push_cast; ring
theorem num_time (n b : ℕ) (hn : 0 < n) (hb : 0 < b) :
    (costAll n b : ℝ) ≤ Anum * b * (n : ℝ) ^ (1 + epsOf n) := by
  have h : (costAll n b : ℝ) ≤ 10 ^ 28 * b * ((n : ℝ) * 2 ^ PN.fexp n) := by
    exact_mod_cast costAll_le n b hn hb
  have hk := PN.key_rpow n hn
  have hb0 : (0 : ℝ) ≤ 10 ^ 28 * b := by positivity
  rw [Anum_cast]
  calc (costAll n b : ℝ) ≤ 10 ^ 28 * b * ((n : ℝ) * 2 ^ PN.fexp n) := h
    _ ≤ 10 ^ 28 * b * (2 ^ PN.fexp 1 * (n : ℝ) ^ (1 + PN.epsP n)) :=
        mul_le_mul_of_nonneg_left hk hb0
    _ = 10 ^ 28 * 2 ^ PN.fexp 1 * b * (n : ℝ) ^ (1 + epsOf n) := by unfold epsOf; ring
theorem num_cap (n b : ℕ) (hn : 0 < n) (hb : 0 < b) :
    (capAll n b : ℝ) ≤ Anum * b * (n : ℝ) ^ (1 + epsOf n) * (Nat.log 2 (n * b + 1) : ℝ) ^ knum := by
  have h : (capAll n b : ℝ) ≤
      10 ^ 9 * b * ((n : ℝ) * 2 ^ PN.fexp n) * (Nat.log 2 (n * b + 1) : ℝ) ^ 3 := by
    exact_mod_cast capAll_le n b hn hb
  have hk := PN.key_rpow n hn
  have hl0 : (0 : ℝ) ≤ (Nat.log 2 (n * b + 1) : ℝ) ^ 3 := by positivity
  have hpos : (0 : ℝ) ≤ 2 ^ PN.fexp 1 * (n : ℝ) ^ (1 + PN.epsP n) := by positivity
  have hb1 : (0 : ℝ) ≤ b := by positivity
  rw [Anum_cast]
  unfold knum epsOf
  calc (capAll n b : ℝ) ≤ 10 ^ 9 * b * ((n : ℝ) * 2 ^ PN.fexp n) *
        (Nat.log 2 (n * b + 1) : ℝ) ^ 3 := h
    _ ≤ 10 ^ 9 * b * (2 ^ PN.fexp 1 * (n : ℝ) ^ (1 + PN.epsP n)) *
        (Nat.log 2 (n * b + 1) : ℝ) ^ 3 := by gcongr
    _ ≤ 10 ^ 28 * b * (2 ^ PN.fexp 1 * (n : ℝ) ^ (1 + PN.epsP n)) *
        (Nat.log 2 (n * b + 1) : ℝ) ^ 3 := by gcongr <;> norm_num
    _ = 10 ^ 28 * 2 ^ PN.fexp 1 * b * (n : ℝ) ^ (1 + PN.epsP n) *
        (Nat.log 2 (n * b + 1) : ℝ) ^ 3 := by ring
theorem num_space (n b : ℕ) (hn : 0 < n) (hb : 0 < b) :
    spaceAll n b ≤ Anum * Nat.log 2 (n + b) := by
  have h := PN.space_le n b hn hb
  have hA : 43000 ≤ Anum := by
    unfold Anum
    calc 43000 ≤ 10 ^ 28 * 1 := by norm_num
      _ ≤ 10 ^ 28 * 2 ^ PN.fexp 1 := Nat.mul_le_mul_left _ Nat.one_le_two_pow
  unfold spaceAll
  exact le_trans h (Nat.mul_le_mul_right _ hA)
end CS494S
end

section
set_option autoImplicit false
namespace CS494S
open CatalyticSorting494.Sorting CS494S.Sort
theorem progL_cost_le (n b : ℕ) :
    10 ^ 6 * (n + 1) * (Nat.log 2 (n + 1) + 1) * (b + WC * (Nat.log 2 (n + b) + 1) + Sof n + 1) ≤
      costL n b := by
  rw [show WC * (Nat.log 2 (n + b) + 1) = Wof n b from rfl]
  unfold costL opCost
  rw [show (10 : ℕ) ^ 6 = 1000000 by norm_num]
  set W := Wof n b
  set S := Sof n
  set l := Nat.log 2 (n + 1)
  have hW : 1 ≤ W := by simp only [W, Wof, Lof]; omega
  have hb : b < b / W * W + W := Nat.lt_div_mul_add (by omega)
  set a := b / W
  have key : b + W + S + 1 ≤ (a + W + 2) * (W + S + 2) := by nlinarith
  calc 1000000 * (n + 1) * (l + 1) * (b + W + S + 1)
      ≤ 1000000 * (n + 1) * (l + 3) * ((a + W + 2) * (W + S + 2)) := by
        apply Nat.mul_le_mul _ key
        apply Nat.mul_le_mul_left; omega
    _ ≤ 1000 * (n + 1) * (l + 3) * (a + W + 2) * (5000 * (W + S + 2)) := by
        have e : 1000 * (n + 1) * (l + 3) * (a + W + 2) * (5000 * (W + S + 2)) =
            5 * (1000000 * (n + 1) * (l + 3) * ((a + W + 2) * (W + S + 2))) := by ring
        rw [e]
        exact Nat.le_mul_of_pos_left _ (by norm_num)
end CS494S
end


