-- Prove2me | Definitions.hex_14.hex_c4.Def_LinearSetReconciliation327_Main_ZR_AsmC
-- name    : LinearSetReconciliation327_Main_ZR_AsmC
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T18:39:07.665536+00:00
-- url     : https://prove2.me/theorems/14c45be6-8ab4-58c2-8471-f425d56cc7a6
-- title:
--   Theorem 6.5 library chunk AsmC
-- statement:
--   Packaged library chunk for the formal proof of Theorem 6.5 (main guarantee) of *Linear Set Reconciliation with $O(d)$ Additive Redundancy*: a word-RAM top layer that runs the Theorem 5.1 hinted sketches, the Pinsketch decoder (Proposition 2.1) and the CR sketch (Proposition 2.3) as black boxes inside a verified emulator, together with the length, time and failure-probability accounting of Section 6.
-- source:
--   Linear Set Reconciliation with O(d) Additive Redundancy, Section 6 (Theorem 6.5, PDF p.31)

import Definitions.hex_af.hex_3b.Def_LinearSetReconciliation327_Main_ZR_AsmA

set_option maxHeartbeats 4000000

section
open Finset
namespace LinearSetReconciliation327.Main.Z
open LinearSetReconciliation327.Main
theorem one_le_lam {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) : 1 ≤ ⌈lg (1 / ε)⌉₊ := by
  have h2 : (2 : ℝ) ≤ 1 / ε := by
    rw [le_div_iff₀ hε]; linarith
  have h1 : (1 : ℝ) ≤ lg (1 / ε) := by
    have h := lg_mono (by norm_num : (0 : ℝ) < 2) h2
    rwa [lg_two] at h
  refine Nat.one_le_iff_ne_zero.mpr ?_
  intro h0
  rw [Nat.ceil_eq_zero] at h0
  linarith
theorem lg_add_two_le {n : ℕ} (hn : 1 ≤ n) : lg ((n : ℝ) + 2) ≤ lg n + 2 := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hle : lg ((n : ℝ) + 2) ≤ lg (4 * (n : ℝ)) := lg_mono (by linarith) (by linarith)
  have h4aux : lg (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, lg_pow (by norm_num) 2, lg_two]
    norm_num
  have h4 : lg (4 * (n : ℝ)) = 2 + lg (n : ℝ) := by
    rw [lg_mul (by norm_num) (ne_of_gt hnpos), h4aux]
  linarith
theorem anA_basic (P : TopParams) (hargs : P.Args) (hreg : P.RowColumnRegime) :
    2 ≤ P.n ∧ 2 * P.d < P.n ∧ 1 ≤ P.d := by
  obtain ⟨hd2, _, _⟩ := hargs
  have hreg1 := hreg.1
  have h2dn : 2 * P.d < P.n := by
    have : ((2 * P.d : ℕ) : ℝ) < (P.n : ℝ) := by push_cast; linarith
    exact_mod_cast this
  exact ⟨by omega, h2dn, by omega⟩
theorem cpow_mono {a a' : ℝ} {p p' n : ℕ} (hn : 2 ≤ n) (ha : 0 ≤ a) (haa : a ≤ a')
    (hp : p ≤ p') : a * lg n ^ p ≤ a' * lg n ^ p' := by
  have h1 : (1 : ℝ) ≤ lg (n : ℝ) := one_le_lg hn
  have h2 : lg (n : ℝ) ^ p ≤ lg (n : ℝ) ^ p' := pow_le_pow_right₀ h1 hp
  have h3 : (0 : ℝ) ≤ lg (n : ℝ) ^ p := pow_nonneg (le_trans zero_le_one h1) _
  calc a * lg n ^ p ≤ a' * lg n ^ p := mul_le_mul_of_nonneg_right haa h3
    _ ≤ a' * lg n ^ p' := mul_le_mul_of_nonneg_left h2 (le_trans ha haa)
theorem P_facts (P : TopParams) (hA : P.A = 10) (hC' : 1 ≤ P.C') (hargs : P.Args)
    (hreg : P.RowColumnRegime) :
    2 ≤ P.n ∧ 2 * P.d < P.n ∧ 1 ≤ P.w ∧ 1 ≤ P.B ∧ P.B ≤ P.N ∧ 1 ≤ P.N ∧ P.N ≤ P.n ∧
    (P.w : ℝ) ≤ lg P.n + 2 ∧ (P.ell : ℝ) ≤ (4 * (P.C' : ℝ) + 1) * (lg P.n + 2) ^ 2 ∧
    P.resid ≤ P.n ∧ P.resid ≤ P.d * (P.B + 1) ∧ 1 ≤ P.ell ∧ P.B ≤ P.ell := by
  obtain ⟨hn, h2dn, hd1⟩ := anA_basic P hargs hreg
  have hd2 : 2 ≤ P.d := hargs.1
  have hw : 1 ≤ P.w := w_pos P hargs hn
  have hN1 : 1 ≤ P.N := by
    have hd0 : (0 : ℝ) < (P.d : ℝ) := by exact_mod_cast (by omega : 0 < P.d)
    have hn0 : (0 : ℝ) < (P.n : ℝ) := by exact_mod_cast (by omega : 0 < P.n)
    have hq : (0 : ℝ) < (P.n : ℝ) / (P.d : ℝ) := div_pos hn0 hd0
    unfold TopParams.N
    refine Nat.one_le_iff_ne_zero.mpr ?_
    intro h0
    rw [Nat.ceil_eq_zero] at h0
    linarith
  have hNn : P.N ≤ P.n := by
    have := comp_N_succ_le hd2 hreg.1
    omega
  have hB1 : 1 ≤ P.B := by
    unfold TopParams.B
    refine le_min hN1 ?_
    have hl : (1 : ℝ) ≤ P.lgn := one_le_lg hn
    have h3 : (1 : ℝ) ≤ lg (P.lgn + 2) := by
      have h := lg_mono (by norm_num : (0 : ℝ) < 2) (by linarith : (2 : ℝ) ≤ P.lgn + 2)
      rwa [lg_two] at h
    have hC : (1 : ℝ) ≤ (P.C' : ℝ) := by exact_mod_cast hC'
    have h4 : (1 : ℝ) ≤ (P.C' : ℝ) * lg (P.lgn + 2) := one_le_mul_one_le hC h3
    refine Nat.one_le_iff_ne_zero.mpr ?_
    intro h0
    rw [Nat.ceil_eq_zero] at h0
    linarith
  have hBN : P.B ≤ P.N := min_le_left _ _
  have hdn2 : 2 * P.d ≤ P.n := le_of_lt h2dn
  refine ⟨hn, h2dn, hw, hB1, hBN, hN1, hNn, w_le_lgn P hn hd1 hdn2, ell_le_C P hn hd1 hdn2,
    min_le_left _ _, le_trans (min_le_right _ _) (min_le_left _ _), ?_, ?_⟩
  · unfold TopParams.ell
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  · unfold TopParams.ell
    exact Nat.le_mul_of_pos_right _ hw
theorem anA_fuel_lt {v A : ℝ} {q cF k : ℕ} (hA : 0 ≤ A) (hv : v ≤ A * ((2 : ℝ) ^ k) ^ q)
    (hk : 1 ≤ k) (hcF : ⌈A⌉₊ + q ≤ cF) : ⌊v⌋₊ < 2 ^ (cF * k) := by
  have hX : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
  have hX1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := by linarith
  have hAc : A < ((2 : ℝ) ^ k) ^ ⌈A⌉₊ := by
    have h1 : A ≤ (⌈A⌉₊ : ℝ) := Nat.le_ceil A
    have h2 : ((⌈A⌉₊ : ℕ) : ℝ) < (2 : ℝ) ^ ⌈A⌉₊ := by exact_mod_cast Nat.lt_two_pow_self
    have h3 : (2 : ℝ) ^ ⌈A⌉₊ ≤ ((2 : ℝ) ^ k) ^ ⌈A⌉₊ := pow_le_pow_left₀ (by norm_num) hX _
    linarith
  have hXq : 0 < ((2 : ℝ) ^ k) ^ q := by positivity
  have h1 : A * ((2 : ℝ) ^ k) ^ q < ((2 : ℝ) ^ k) ^ ⌈A⌉₊ * ((2 : ℝ) ^ k) ^ q :=
    mul_lt_mul_of_pos_right hAc hXq
  have h2 : ((2 : ℝ) ^ k) ^ ⌈A⌉₊ * ((2 : ℝ) ^ k) ^ q ≤ ((2 : ℝ) ^ k) ^ cF := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hX1 hcF
  have h3 : ((2 : ℝ) ^ k) ^ cF = (2 : ℝ) ^ (cF * k) := by rw [← pow_mul, mul_comm]
  rw [Nat.floor_lt' (pow_pos (by norm_num) _).ne']
  push_cast
  linarith
theorem anA_clog (n : ℕ) (hn : 2 ≤ n) :
    1 ≤ Nat.clog 2 n ∧ (n : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 n) ∧ lg (n : ℝ) ≤ (Nat.clog 2 n : ℝ) ∧
      (Nat.clog 2 n : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 n) := by
  refine ⟨Nat.clog_pos (by norm_num) (by omega), ?_, ?_, ?_⟩
  · exact_mod_cast Nat.le_pow_clog (by norm_num) n
  · exact le_trans (Nat.le_ceil _) (by exact_mod_cast comp_ceil_lg_le_clog (by omega))
  · exact_mod_cast (Nat.lt_two_pow_self).le
theorem anA_lglg_sq {n : ℕ} (hn : 2 ≤ n) : lg (lg (n : ℝ)) ^ 2 ≤ 5 * lg (n : ℝ) := by
  have hy1 : (1 : ℝ) ≤ lg (n : ℝ) := one_le_lg hn
  have ht0 : 0 ≤ lg (lg (n : ℝ)) := lg_lg_nonneg hn
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = lg (n : ℝ) := ⟨_, rfl⟩
  rw [← hy] at hy1 ht0 ⊢
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = lg y := ⟨_, rfl⟩
  rw [← ht] at ht0 ⊢
  have hypos : (0 : ℝ) < y := by linarith
  have hy2 : y = (2 : ℝ) ^ t := by
    rw [ht]
    exact (Real.rpow_logb (by norm_num) (by norm_num) hypos).symm
  have hexp : (2 : ℝ) ^ t = Real.exp (Real.log 2 * t) := Real.rpow_def_of_pos (by norm_num) t
  have hl : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hx0 : 0 ≤ Real.log 2 * t := mul_nonneg (by linarith) ht0
  have hq := Real.quadratic_le_exp_of_nonneg hx0
  have hl2 : (2 / 5 : ℝ) ≤ Real.log 2 ^ 2 := by nlinarith
  have h5 : t ^ 2 ≤ (5 / 2) * (Real.log 2 * t) ^ 2 := by
    have := mul_le_mul_of_nonneg_right hl2 (sq_nonneg t)
    nlinarith
  rw [hy2, hexp]
  nlinarith
theorem asm_cF (cW5 cW21 cW23 Cd5 Cu5 K21 K23 : ℝ) (pu5 p21 : ℕ) : ∃ cF : ℕ,
    (∀ n : ℕ, 2 ≤ n → ∀ (x : ℕ) (y c : ℝ), (c = cW5 ∨ c = cW21 ∨ c = cW23) → 0 ≤ y →
      y ≤ lg n + 2 → (x : ℝ) ≤ c * y → x ≤ cF * Nat.clog 2 n) ∧
    (∀ n d B w t : ℕ, 2 ≤ n → d ≤ n → B ≤ n → (w : ℝ) ≤ lg n + 2 → t ≤ n →
      fuUp5 Cu5 pu5 n < 2 ^ (cF * Nat.clog 2 n) ∧ fuDec5 Cd5 n d < 2 ^ (cF * Nat.clog 2 n) ∧
      fuPin K21 p21 B w < 2 ^ (cF * Nat.clog 2 n) ∧ fuUpCR K23 n < 2 ^ (cF * Nat.clog 2 n) ∧
      fuDecCR K23 n t < 2 ^ (cF * Nat.clog 2 n)) := by
  have ha0 : (0 : ℝ) ≤ |cW5| + |cW21| + |cW23| := by positivity
  refine ⟨⌈3 * (|cW5| + |cW21| + |cW23|)⌉₊ + (⌈|Cu5|⌉₊ + pu5) +
    (⌈|Cd5|⌉₊ + (1 + ⌈10 * |Cd5|⌉₊)) + (⌈|K21| * 4 ^ p21⌉₊ + p21) + (⌈9 * |K23|⌉₊ + 2) +
    (⌈10 * |K23|⌉₊ + 3), ?_, ?_⟩
  · intro n hn x y c hc hy0 hy hx
    obtain ⟨hk1, -, hlgk, -⟩ := anA_clog n hn
    have hca : |c| ≤ |cW5| + |cW21| + |cW23| := by
      rcases hc with h | h | h <;> rw [h] <;>
        linarith [abs_nonneg cW5, abs_nonneg cW21, abs_nonneg cW23]
    have hk1R : (1 : ℝ) ≤ (Nat.clog 2 n : ℝ) := by exact_mod_cast hk1
    have h1 : (x : ℝ) ≤ |c| * y := hx.trans (mul_le_mul_of_nonneg_right (le_abs_self c) hy0)
    have hy3 : y ≤ 3 * (Nat.clog 2 n : ℝ) := by linarith
    have h2 : |c| * y ≤ (|cW5| + |cW21| + |cW23|) * (3 * (Nat.clog 2 n : ℝ)) :=
      mul_le_mul hca hy3 hy0 ha0
    have h3 : (|cW5| + |cW21| + |cW23|) * (3 * (Nat.clog 2 n : ℝ)) ≤
        (⌈3 * (|cW5| + |cW21| + |cW23|)⌉₊ : ℝ) * (Nat.clog 2 n : ℝ) := by
      have := mul_le_mul_of_nonneg_right (Nat.le_ceil (3 * (|cW5| + |cW21| + |cW23|)))
        (by positivity : (0 : ℝ) ≤ (Nat.clog 2 n : ℝ))
      linarith
    have h4 : x ≤ ⌈3 * (|cW5| + |cW21| + |cW23|)⌉₊ * Nat.clog 2 n := by
      have : (x : ℝ) ≤ ((⌈3 * (|cW5| + |cW21| + |cW23|)⌉₊ * Nat.clog 2 n : ℕ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast this
    exact h4.trans (Nat.mul_le_mul_right _ (by omega))
  · intro n d B w t hn hd hB hw ht
    obtain ⟨hk1, hnX, hlgk, hkX⟩ := anA_clog n hn
    set X : ℝ := (2 : ℝ) ^ (Nat.clog 2 n) with hXdef
    have hX2 : (2 : ℝ) ≤ X := by
      have : ((2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      push_cast at this
      linarith
    have hL1 : (1 : ℝ) ≤ lg (n : ℝ) := one_le_lg hn
    have hLX : lg (n : ℝ) ≤ X := hlgk.trans hkX
    have hnR : (n : ℝ) ≤ X := hnX
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · 
      unfold fuUp5
      refine anA_fuel_lt (A := |Cu5|) (q := pu5) (abs_nonneg _) ?_ hk1 (by omega)
      calc Cu5 * lg (n : ℝ) ^ pu5 ≤ |Cu5| * lg (n : ℝ) ^ pu5 :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg (by linarith) _)
        _ ≤ |Cu5| * X ^ pu5 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hLX _) (abs_nonneg _)
    · 
      unfold fuDec5
      refine anA_fuel_lt (A := |Cd5|) (q := 1 + ⌈10 * |Cd5|⌉₊) (abs_nonneg _) ?_ hk1 (by omega)
      have hdX : (d : ℝ) ≤ X := le_trans (by exact_mod_cast hd) hnR
      have ht2 := anA_lglg_sq hn
      have e1 : Real.exp (Cd5 * lg (lg (n : ℝ)) ^ 2) ≤ Real.exp (|Cd5| * lg (lg (n : ℝ)) ^ 2) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))
      have hk0 : (0 : ℝ) ≤ (Nat.clog 2 n : ℝ) := by positivity
      have e2 : |Cd5| * lg (lg (n : ℝ)) ^ 2 ≤ |Cd5| * (5 * (Nat.clog 2 n : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      have e3 : Real.exp (|Cd5| * (5 * (Nat.clog 2 n : ℝ))) ≤ X ^ ⌈10 * |Cd5|⌉₊ := by
        have hXm : X ^ ⌈10 * |Cd5|⌉₊ =
            Real.exp (((Nat.clog 2 n * ⌈10 * |Cd5|⌉₊ : ℕ) : ℝ) * Real.log 2) := by
          rw [Real.exp_nat_mul, Real.exp_log (by norm_num), hXdef, ← pow_mul]
        rw [hXm]
        apply Real.exp_le_exp.mpr
        have hm : 10 * |Cd5| ≤ (⌈10 * |Cd5|⌉₊ : ℝ) := Nat.le_ceil _
        have hl : (1 / 2 : ℝ) < Real.log 2 := by
          have := Real.log_two_gt_d9
          linarith
        have hm0 : (0 : ℝ) ≤ (⌈10 * |Cd5|⌉₊ : ℝ) := by positivity
        have hkm0 : (0 : ℝ) ≤ (Nat.clog 2 n : ℝ) * (⌈10 * |Cd5|⌉₊ : ℝ) := by positivity
        have s1 : (Nat.clog 2 n : ℝ) * (⌈10 * |Cd5|⌉₊ : ℝ) * (1 / 2) ≤
            (Nat.clog 2 n : ℝ) * (⌈10 * |Cd5|⌉₊ : ℝ) * Real.log 2 :=
          mul_le_mul_of_nonneg_left hl.le hkm0
        have s2 : (Nat.clog 2 n : ℝ) * (10 * |Cd5|) ≤
            (Nat.clog 2 n : ℝ) * (⌈10 * |Cd5|⌉₊ : ℝ) :=
          mul_le_mul_of_nonneg_left hm hk0
        push_cast
        nlinarith
      have hE0 : 0 ≤ Real.exp (Cd5 * lg (lg (n : ℝ)) ^ 2) := (Real.exp_pos _).le
      calc Cd5 * (d : ℝ) * Real.exp (Cd5 * lg (lg (n : ℝ)) ^ 2)
          ≤ |Cd5| * (d : ℝ) * Real.exp (Cd5 * lg (lg (n : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) hE0
        _ ≤ |Cd5| * X * X ^ ⌈10 * |Cd5|⌉₊ :=
            mul_le_mul (mul_le_mul_of_nonneg_left hdX (abs_nonneg _))
              (e1.trans ((Real.exp_le_exp.mpr e2).trans e3)) hE0 (by positivity)
        _ = |Cd5| * X ^ (1 + ⌈10 * |Cd5|⌉₊) := by rw [pow_add, pow_one]; ring
    · 
      unfold fuPin
      refine anA_fuel_lt (A := |K21| * 4 ^ p21) (q := p21) (by positivity) ?_ hk1 (by omega)
      have hBX : (B : ℝ) ≤ X := le_trans (by exact_mod_cast hB) hnR
      have hs : (B : ℝ) + w + 1 ≤ 4 * X := by linarith
      have hs0 : (0 : ℝ) ≤ (B : ℝ) + w + 1 := by positivity
      calc K21 * ((B : ℝ) + w + 1) ^ p21 ≤ |K21| * ((B : ℝ) + w + 1) ^ p21 :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hs0 _)
        _ ≤ |K21| * (4 * X) ^ p21 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0 hs _) (abs_nonneg _)
        _ = |K21| * 4 ^ p21 * X ^ p21 := by rw [mul_pow]; ring
    · 
      unfold fuUpCR
      refine anA_fuel_lt (A := 9 * |K23|) (q := 2) (by positivity) ?_ hk1 (by omega)
      have h3 : lg ((n : ℝ) + 2) ≤ 3 * X := by
        have := lg_add_two_le_three hn
        linarith
      have h0 : 0 ≤ lg ((n : ℝ) + 2) := lg_nonneg (by
        have : (0 : ℝ) ≤ (n : ℝ) := by positivity
        linarith)
      calc K23 * lg ((n : ℝ) + 2) ^ 2 ≤ |K23| * lg ((n : ℝ) + 2) ^ 2 :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
        _ ≤ |K23| * (3 * X) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h3 _) (abs_nonneg _)
        _ = 9 * |K23| * X ^ 2 := by ring
    · 
      unfold fuDecCR
      refine anA_fuel_lt (A := 10 * |K23|) (q := 3) (by positivity) ?_ hk1 (by omega)
      have h3 : lg ((n : ℝ) + 2) ≤ 3 * X := by
        have := lg_add_two_le_three hn
        linarith
      have h0 : 0 ≤ lg ((n : ℝ) + 2) := lg_nonneg (by
        have : (0 : ℝ) ≤ (n : ℝ) := by positivity
        linarith)
      have htn : (t : ℝ) ≤ (n : ℝ) := by exact_mod_cast ht
      have htX : (t : ℝ) ≤ X := htn.trans hnR
      have hlt : lg ((t : ℝ) + 2) ≤ lg ((n : ℝ) + 2) := lg_mono (by positivity) (by linarith)
      have hlt0 : 0 ≤ lg ((t : ℝ) + 2) := lg_nonneg (by
        have : (0 : ℝ) ≤ (t : ℝ) := by positivity
        linarith)
      have hy : (t : ℝ) * lg ((t : ℝ) + 2) * lg ((n : ℝ) + 2) ≤ X * (3 * X) * (3 * X) :=
        mul_le_mul (mul_le_mul htX (hlt.trans h3) hlt0 (by linarith)) h3 h0 (by positivity)
      have hX3 : (1 : ℝ) ≤ X ^ 3 := one_le_pow₀ (by linarith)
      have hmax : max 1 ((t : ℝ) * lg ((t : ℝ) + 2) * lg ((n : ℝ) + 2)) ≤ 10 * X ^ 3 := by
        refine max_le (by linarith) ?_
        nlinarith
      have hm0 : (0 : ℝ) ≤ max 1 ((t : ℝ) * lg ((t : ℝ) + 2) * lg ((n : ℝ) + 2)) :=
        le_trans zero_le_one (le_max_left _ _)
      calc K23 * max 1 ((t : ℝ) * lg ((t : ℝ) + 2) * lg ((n : ℝ) + 2))
          ≤ |K23| * max 1 ((t : ℝ) * lg ((t : ℝ) + 2) * lg ((n : ℝ) + 2)) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) hm0
        _ ≤ |K23| * (10 * X ^ 3) := mul_le_mul_of_nonneg_left hmax (abs_nonneg _)
        _ = 10 * |K23| * X ^ 3 := by ring
theorem harith2 (P : TopParams) (hA : P.A = 10) (hC' : 10 ≤ P.C') (hargs : P.Args)
    (hreg : P.RowColumnRegime) :
    ((2 * P.ell + 2 : ℕ) : ℝ) * ((2 : ℝ) ^ P.lamStar)⁻¹ ≤ ((2 : ℝ) ^ (P.lam + 1))⁻¹ := by
  have hC1 : 1 ≤ P.C' := by omega
  obtain ⟨hn, -, -, -, -, -, -, -, hell, -⟩ := P_facts P hA hC1 hargs hreg
  have hnR : (2 : ℝ) ≤ (P.n : ℝ) := by exact_mod_cast hn
  have h4 : lg (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, lg_pow (by norm_num) 2, lg_two]
    norm_num
  have hu2 : (2 : ℝ) ≤ lg ((P.n : ℝ) + 2) := by
    have h := lg_mono (by norm_num : (0 : ℝ) < 4) (by linarith : (4 : ℝ) ≤ (P.n : ℝ) + 2)
    rwa [h4] at h
  have hlgn_le : lg (P.n : ℝ) ≤ lg ((P.n : ℝ) + 2) := lg_mono (by linarith) (by linarith)
  have hlgn1 : (1 : ℝ) ≤ lg (P.n : ℝ) := one_le_lg hn
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = lg ((P.n : ℝ) + 2) := ⟨_, rfl⟩
  rw [← hu] at hu2 hlgn_le
  have hsq : (lg (P.n : ℝ) + 2) ^ 2 ≤ 4 * u ^ 2 := by nlinarith
  have hC0 : (0 : ℝ) ≤ (P.C' : ℝ) := by positivity
  have hell' : (P.ell : ℝ) ≤ (4 * (P.C' : ℝ) + 1) * (4 * u ^ 2) :=
    le_trans hell (mul_le_mul_of_nonneg_left hsq (by positivity))
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = ⌈lg (lg ((P.n : ℝ) + 2))⌉₊ := ⟨_, rfl⟩
  have hupos : (0 : ℝ) < u := by linarith
  have h2c : u ≤ (2 : ℝ) ^ c := by
    have hlg : (2 : ℝ) ^ Real.logb 2 u = u := Real.rpow_logb (by norm_num) (by norm_num) hupos
    have hce : lg u ≤ (c : ℝ) := by rw [hc, hu]; exact Nat.le_ceil _
    calc u = (2 : ℝ) ^ Real.logb 2 u := hlg.symm
      _ ≤ (2 : ℝ) ^ (c : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hce
      _ = (2 : ℝ) ^ c := Real.rpow_natCast 2 c
  have hls : P.lamStar = P.lam + c * P.C' + P.C' := by
    unfold TopParams.lamStar
    rw [hc]
    ring
  have hpowN : ∀ m : ℕ, 10 ≤ m → 64 * m + 20 ≤ 2 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      have h64 : 64 ≤ 2 ^ m := by
        have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hm
        have h10 : (2 : ℕ) ^ 10 = 1024 := by norm_num
        omega
      rw [pow_succ]
      omega
  have hpowC : 64 * (P.C' : ℝ) + 20 ≤ (2 : ℝ) ^ P.C' := by
    exact_mod_cast hpowN P.C' hC'
  have huC : u ^ 2 ≤ u ^ P.C' := pow_le_pow_right₀ (by linarith) (by omega)
  have huc : u ^ P.C' ≤ ((2 : ℝ) ^ c) ^ P.C' := pow_le_pow_left₀ (by linarith) h2c _
  have hu1 : (1 : ℝ) ≤ u ^ 2 := by nlinarith
  have k1 : 4 * ((P.ell : ℝ) + 1) ≤ (64 * (P.C' : ℝ) + 20) * u ^ 2 := by nlinarith
  have k2 : (64 * (P.C' : ℝ) + 20) * u ^ 2 ≤ (2 : ℝ) ^ P.C' * u ^ 2 :=
    mul_le_mul_of_nonneg_right hpowC (by positivity)
  have k3 : (2 : ℝ) ^ P.C' * u ^ 2 ≤ (2 : ℝ) ^ P.C' * ((2 : ℝ) ^ c) ^ P.C' :=
    mul_le_mul_of_nonneg_left (huC.trans huc) (by positivity)
  have hX : 4 * ((P.ell : ℝ) + 1) ≤ ((2 : ℝ) ^ c) ^ P.C' * (2 : ℝ) ^ P.C' := by
    linarith
  have hS : (2 : ℝ) ^ P.lamStar = (2 : ℝ) ^ P.lam * (((2 : ℝ) ^ c) ^ P.C' * (2 : ℝ) ^ P.C') := by
    rw [hls, pow_add, pow_add, pow_mul]
    ring
  have key : ((2 * P.ell + 2 : ℕ) : ℝ) * (2 : ℝ) ^ (P.lam + 1) ≤ (2 : ℝ) ^ P.lamStar := by
    rw [hS]
    push_cast
    calc (2 * (P.ell : ℝ) + 2) * (2 : ℝ) ^ (P.lam + 1)
        = (2 : ℝ) ^ P.lam * (4 * ((P.ell : ℝ) + 1)) := by ring
      _ ≤ (2 : ℝ) ^ P.lam * (((2 : ℝ) ^ c) ^ P.C' * (2 : ℝ) ^ P.C') :=
        mul_le_mul_of_nonneg_left hX (by positivity)
  have hb : (0 : ℝ) < (2 : ℝ) ^ (P.lam + 1) := by positivity
  have hcpos : (0 : ℝ) < (2 : ℝ) ^ P.lamStar := by positivity
  rw [mul_inv_le_iff₀ hcpos, inv_mul_eq_div, le_div_iff₀ hb]
  exact key
theorem tog2_num (Kt : ℕ) (Cu5 K23 : ℝ) (pu5 C' : ℕ) (hCu5 : 0 < Cu5) (hK23 : 0 < K23) :
    ∃ (Cu : ℝ) (pu : ℕ), 0 < Cu ∧
      ∀ {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F] (E : RAMEnv) (D : M2 F),
      D.P.A = 10 → D.P.C' = C' → D.P.Args → D.P.RowColumnRegime →
      (∀ s : Fin D.P.ell, (tplAt E.det (kapChild s.val)).fuelUp = fuUp5 Cu5 pu5 D.P.n) →
      (tplAt E.det (kapCR D.P.ell D.P.B)).fuelUp = fuUpCR K23 D.P.n →
      ((Kt * (∑ s : Fin D.P.ell, ((tplAt E.det (kapChild s.val)).fuelUp + 1) +
          (tplAt E.det (kapCR D.P.ell D.P.B)).fuelUp + 1) : ℕ) : ℝ) + 64 ≤
        Cu * lg D.P.n ^ pu := by
  have hC0 : (0 : ℝ) ≤ (C' : ℝ) := by positivity
  refine ⟨(Kt : ℝ) * (9 * (4 * (C' : ℝ) + 1) * (Cu5 + 1) + 9 * K23 + 1) + 64, pu5 + 2,
    by positivity, ?_⟩
  intro F _ _ _ E D hA hC hargs hreg hup hcr
  obtain ⟨hn, h2dn, hd1⟩ := anA_basic D.P hargs hreg
  have hell := ell_le_C D.P hn hd1 (le_of_lt h2dn)
  rw [hC] at hell
  have hsum : ∑ s : Fin D.P.ell, ((tplAt E.det (kapChild s.val)).fuelUp + 1) =
      D.P.ell * (fuUp5 Cu5 pu5 D.P.n + 1) := by
    calc ∑ s : Fin D.P.ell, ((tplAt E.det (kapChild s.val)).fuelUp + 1)
        = ∑ _s : Fin D.P.ell, (fuUp5 Cu5 pu5 D.P.n + 1) :=
          Finset.sum_congr rfl (fun s _ => by rw [hup s])
      _ = D.P.ell * (fuUp5 Cu5 pu5 D.P.n + 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [hsum, hcr]
  push_cast
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = lg (D.P.n : ℝ) := ⟨_, rfl⟩
  rw [← hL] at hell ⊢
  have hL1 : (1 : ℝ) ≤ L := by rw [hL]; exact one_le_lg hn
  have hfu : (fuUp5 Cu5 pu5 D.P.n : ℝ) ≤ Cu5 * L ^ pu5 := by
    rw [hL]; exact Nat.floor_le (by have := one_le_lg hn; positivity)
  have hfc : (fuUpCR K23 D.P.n : ℝ) ≤ K23 * lg ((D.P.n : ℝ) + 2) ^ 2 :=
    Nat.floor_le (by positivity)
  have h3 : lg ((D.P.n : ℝ) + 2) ≤ 3 * L := by rw [hL]; exact lg_add_two_le_three hn
  have hnR : (0 : ℝ) ≤ (D.P.n : ℝ) := by positivity
  have h3' : lg ((D.P.n : ℝ) + 2) ^ 2 ≤ 9 * L ^ 2 :=
    sq_le_nine_sq (lg_nonneg (by linarith)) h3 (by linarith)
  have hell2 : (D.P.ell : ℝ) ≤ 9 * (4 * (C' : ℝ) + 1) * L ^ 2 := by
    have := sq_add_two_sq_le hL1
    calc (D.P.ell : ℝ) ≤ (4 * (C' : ℝ) + 1) * (L + 2) ^ 2 := hell
      _ ≤ (4 * (C' : ℝ) + 1) * (9 * L ^ 2) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = 9 * (4 * (C' : ℝ) + 1) * L ^ 2 := by ring
  have hLp : (1 : ℝ) ≤ L ^ pu5 := one_le_pow₀ hL1
  have hL2 : L ^ 2 ≤ L ^ (pu5 + 2) := pow_le_pow_right₀ hL1 (by omega)
  have hQ1 : (1 : ℝ) ≤ L ^ (pu5 + 2) := one_le_pow₀ hL1
  have hL2' : L ^ (pu5 + 2) = L ^ pu5 * L ^ 2 := by ring
  have hfu1 : (fuUp5 Cu5 pu5 D.P.n : ℝ) + 1 ≤ (Cu5 + 1) * L ^ pu5 := by nlinarith
  have hA1 : (D.P.ell : ℝ) * ((fuUp5 Cu5 pu5 D.P.n : ℝ) + 1) ≤
      9 * (4 * (C' : ℝ) + 1) * (Cu5 + 1) * L ^ (pu5 + 2) := by
    calc (D.P.ell : ℝ) * ((fuUp5 Cu5 pu5 D.P.n : ℝ) + 1)
        ≤ (9 * (4 * (C' : ℝ) + 1) * L ^ 2) * ((Cu5 + 1) * L ^ pu5) :=
          mul_le_mul hell2 hfu1 (by positivity) (by positivity)
      _ = 9 * (4 * (C' : ℝ) + 1) * (Cu5 + 1) * L ^ (pu5 + 2) := by rw [hL2']; ring
  have hA2 : (fuUpCR K23 D.P.n : ℝ) ≤ 9 * K23 * L ^ (pu5 + 2) := by
    have := mul_le_mul_of_nonneg_left h3' (le_of_lt hK23)
    have := mul_le_mul_of_nonneg_left hL2 (le_of_lt hK23)
    nlinarith
  have hsumR : (D.P.ell : ℝ) * ((fuUp5 Cu5 pu5 D.P.n : ℝ) + 1) + (fuUpCR K23 D.P.n : ℝ) + 1 ≤
      (9 * (4 * (C' : ℝ) + 1) * (Cu5 + 1) + 9 * K23 + 1) * L ^ (pu5 + 2) := by
    nlinarith
  have hKt : (0 : ℝ) ≤ (Kt : ℝ) := by positivity
  have := mul_le_mul_of_nonneg_left hsumR hKt
  nlinarith
end LinearSetReconciliation327.Main.Z
end

section
open Finset
namespace LinearSetReconciliation327.Main.Z
open LinearSetReconciliation327.Main
theorem anb_boOf_full {L : ℕ} (Ms : Fin L → ℕ) : boOf Ms L = ∑ t, Ms t := by
  unfold boOf
  exact Finset.sum_congr rfl fun t _ => if_pos t.isLt
theorem anb_sum_ell_reindex (P : TopParams) (f : ℕ → ℕ → ℝ) :
    ∑ s : Fin P.ell, f (P.wordIdx s).val (P.bitIdx s).val =
      ∑ a ∈ range P.B, ∑ k ∈ range P.w, f a k := by
  rw [← sum_fin_prod_eq_sum_range]
  refine (Fintype.sum_equiv (finProdFinEquiv (m := P.B) (n := P.w))
    (fun p => f p.1.val p.2.val)
    (fun s : Fin (P.B * P.w) => f (P.wordIdx s).val (P.bitIdx s).val) ?_).symm
  rintro ⟨a, k⟩
  have hw : 0 < P.w := k.pos
  have hv : (finProdFinEquiv (a, k) : ℕ) = k.val + P.w * a.val := finProdFinEquiv_apply_val _
  have h1 : (P.wordIdx (finProdFinEquiv (a, k))).val = a.val := by
    show (finProdFinEquiv (a, k) : ℕ) / P.w = a.val
    rw [hv, Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt k.isLt, zero_add]
  have h2 : (P.bitIdx (finProdFinEquiv (a, k))).val = k.val := by
    show (finProdFinEquiv (a, k) : ℕ) % P.w = k.val
    rw [hv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt k.isLt]
  simp only [h1, h2]
theorem anb_lam_le (lam ell : ℕ) (c x : ℝ) (hlam : 1 ≤ lam) (hc : 1 ≤ c) (hx : 1 ≤ x)
    (hell : (ell : ℝ) ≤ c * (x + 2) ^ 2) :
    ((lam + ell + 1 : ℕ) : ℝ) ≤ 11 * c * (lam : ℝ) * x ^ 2 := by
  push_cast
  have hl : (1 : ℝ) ≤ lam := by exact_mod_cast hlam
  have h9 : (x + 2) ^ 2 ≤ 9 * x ^ 2 := sq_add_two_sq_le hx
  have hx2 : (1 : ℝ) ≤ x ^ 2 := one_le_sq hx
  have hcx : (1 : ℝ) ≤ c * x ^ 2 := one_le_mul_one_le hc hx2
  have he : (ell : ℝ) ≤ 9 * (c * x ^ 2) := by nlinarith
  have he0 : (0 : ℝ) ≤ ell := Nat.cast_nonneg _
  have h1 : (lam : ℝ) + ell + 1 ≤ lam * (ell + 2) := by nlinarith
  have h2 : (ell : ℝ) + 2 ≤ 11 * (c * x ^ 2) := by linarith
  have h3 : (lam : ℝ) * (ell + 2) ≤ lam * (11 * (c * x ^ 2)) :=
    mul_le_mul_of_nonneg_left h2 (by linarith)
  nlinarith
theorem len2 (C₁ C₂ C₃ α K63 K23 : ℝ) (p₁ C' : ℕ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hC₃ : 0 ≤ C₃) (_hα : 0 ≤ α) (hK63 : 0 ≤ K63) (hK23 : 0 ≤ K23) (hC' : 1 ≤ C') :
    ∃ (Cl : ℝ) (pl : ℕ), 0 ≤ Cl ∧ ∀ (n d lam : ℕ),
      let P : TopParams := ⟨10, C', n, d, lam⟩
      P.Args → P.RowColumnRegime → ∀ (Ms : Fin P.ell → ℕ) (R : ℕ),
      (∀ s, (Ms s : ℝ) ≤ (1 + C₁ / lg n) * ((P.capX (P.wordIdx s).val : ℝ) +
          α * hN d (P.capY (P.wordIdx s).val (P.bitIdx s).val)) + C₂ * ((d : ℝ) / lg n ^ 8) +
          C₃ * ((lam + P.ell + 1 : ℕ) : ℝ) * lg n ^ p₁) →
      (∑ a ∈ range P.B, ∑ k ∈ range P.w, ((P.capX a : ℝ) + α * hN d (P.capY a k)) ≤
        (d : ℝ) * P.w + K63 * d + K63 * ((C' : ℝ) * d / P.lgn)) →
      (R : ℝ) ≤ K23 * ((P.resid : ℝ) * lg ((n : ℝ) + 2) ^ 2) →
      ((boOf Ms P.ell + R : ℕ) : ℝ) ≤ L n d + Cl * d + Cl * (lam : ℝ) * lg n ^ pl := by
  have hcast : ((4 * C' + 1 : ℕ) : ℝ) = 4 * (C' : ℝ) + 1 := by push_cast; ring
  have hC0 : (0 : ℝ) ≤ (C' : ℝ) := Nat.cast_nonneg _
  have hc1 : (1 : ℝ) ≤ ((4 * C' + 1 : ℕ) : ℝ) := by rw [hcast]; linarith
  have hCC : (C' : ℝ) ≤ ((4 * C' + 1 : ℕ) : ℝ) := by rw [hcast]; linarith
  refine ⟨3 + 3 * C₁ + (1 + C₁) * K63 * (1 + ((4 * C' + 1 : ℕ) : ℝ)) +
      9 * C₂ * ((4 * C' + 1 : ℕ) : ℝ) + 45 * K23 +
      9 * (11 * ((4 * C' + 1 : ℕ) : ℝ) * C₃) * ((4 * C' + 1 : ℕ) : ℝ), p₁ + 4,
      by positivity, ?_⟩
  intro n d lam P hargs hreg Ms R hMs hS hR
  have hd2 : 2 ≤ d := hargs.1
  have hdn' : d ≤ n := hargs.2.1
  have hlam : 1 ≤ lam := hargs.2.2
  have hn : 2 ≤ n := le_trans hd2 hdn'
  have hd : 1 ≤ d := by omega
  have hdn : 2 * d ≤ n := by
    have h := hreg.1
    have h' : ((2 * d : ℕ) : ℝ) < (n : ℝ) := by
      push_cast
      have : (P.d : ℝ) < (P.n : ℝ) / 2 := h
      change (d : ℝ) < (n : ℝ) / 2 at this
      linarith
    exact_mod_cast h'.le
  have hx1 : (1 : ℝ) ≤ lg (n : ℝ) := one_le_lg hn
  have hx0 : (0 : ℝ) < lg (n : ℝ) := lt_of_lt_of_le zero_lt_one hx1
  have hell0 : (P.ell : ℝ) ≤ (4 * (P.C' : ℝ) + 1) * (lg (P.n : ℝ) + 2) ^ 2 :=
    ell_le_C P hn hd hdn
  have hell : (P.ell : ℝ) ≤ ((4 * C' + 1 : ℕ) : ℝ) * (lg (n : ℝ) + 2) ^ 2 := by
    rw [hcast]; exact hell0
  have hw : (P.w : ℝ) ≤ lg (n : ℝ) + 2 := w_le_lgn P hn hd hdn
  have hdw : (d : ℝ) * P.w ≤ L n d + 3 * (d : ℝ) := d_mul_w_le n d hd hdn
  have hCR : (R : ℝ) ≤ 45 * K23 * (d : ℝ) := by
    have h := cr_length_le 10 (by norm_num) K23 hK23 n d P.resid P.eta rfl hd
      (resid_le_two_eta P hn hd) (one_le_eta_mul_d P hargs hreg hC' (by norm_num) hn) hn
    linarith
  set S : ℝ := ∑ a ∈ range P.B, ∑ k ∈ range P.w, ((P.capX a : ℝ) + α * hN d (P.capY a k))
    with hSdef
  have hS' : S ≤ (d : ℝ) * P.w + K63 * (d : ℝ) +
      K63 * (((4 * C' + 1 : ℕ) : ℝ) * (d : ℝ) / lg (n : ℝ)) := by
    have h1 : (C' : ℝ) * d / lg (n : ℝ) ≤ ((4 * C' + 1 : ℕ) : ℝ) * (d : ℝ) / lg (n : ℝ) := by
      rw [div_le_div_iff_of_pos_right hx0]
      exact mul_le_mul_of_nonneg_right hCC (Nat.cast_nonneg _)
    have h2 := mul_le_mul_of_nonneg_left h1 hK63
    have h3 : S ≤ (d : ℝ) * P.w + K63 * d + K63 * ((C' : ℝ) * d / lg (n : ℝ)) := hS
    linarith
  have hsum := sum_child_length_le (ι := Fin P.ell) (α := α) (C₁ := C₁) (C₂ := C₂) (C₃ := C₃)
    (p₁ := p₁) (n := n) (d := d) (lam := lam + P.ell + 1)
    (fun s => P.capX (P.wordIdx s).val) (fun s => P.capY (P.wordIdx s).val (P.bitIdx s).val)
    (fun s => (Ms s : ℝ)) hMs
  have hre : ∑ s : Fin P.ell, ((P.capX (P.wordIdx s).val : ℝ) +
      α * hN d (P.capY (P.wordIdx s).val (P.bitIdx s).val)) = S :=
    anb_sum_ell_reindex P (fun a k => (P.capX a : ℝ) + α * hN d (P.capY a k))
  rw [hre, Fintype.card_fin] at hsum
  have hΛ : ((lam + P.ell + 1 : ℕ) : ℝ) ≤ 11 * ((4 * C' + 1 : ℕ) : ℝ) * (lam : ℝ) * lg (n : ℝ) ^ 2 :=
    anb_lam_le lam P.ell _ _ hlam hc1 hx1 hell
  have hpow : (0 : ℝ) ≤ lg (n : ℝ) ^ p₁ := pow_nonneg hx0.le _
  have hell00 : (0 : ℝ) ≤ (P.ell : ℝ) := Nat.cast_nonneg _
  have hterm : (P.ell : ℝ) * (C₃ * ((lam + P.ell + 1 : ℕ) : ℝ) * lg (n : ℝ) ^ p₁) ≤
      11 * ((4 * C' + 1 : ℕ) : ℝ) * C₃ * (P.ell : ℝ) * (lam : ℝ) * lg (n : ℝ) ^ (p₁ + 2) := by
    have h := mul_le_mul_of_nonneg_left hΛ (mul_nonneg (mul_nonneg hell00 hC₃) hpow)
    calc (P.ell : ℝ) * (C₃ * ((lam + P.ell + 1 : ℕ) : ℝ) * lg (n : ℝ) ^ p₁)
        = ((P.ell : ℝ) * C₃ * lg (n : ℝ) ^ p₁) * ((lam + P.ell + 1 : ℕ) : ℝ) := by ring
      _ ≤ ((P.ell : ℝ) * C₃ * lg (n : ℝ) ^ p₁) *
          (11 * ((4 * C' + 1 : ℕ) : ℝ) * (lam : ℝ) * lg (n : ℝ) ^ 2) := h
      _ = 11 * ((4 * C' + 1 : ℕ) : ℝ) * C₃ * (P.ell : ℝ) * (lam : ℝ) *
          lg (n : ℝ) ^ (p₁ + 2) := by rw [pow_add]; ring
  have hM : ((boOf Ms P.ell + R : ℕ) : ℝ) ≤ (R : ℝ) + (1 + C₁ / lg (n : ℝ)) * S
      + (P.ell : ℝ) * (C₂ * ((d : ℝ) / lg (n : ℝ) ^ 8))
      + (11 * ((4 * C' + 1 : ℕ) : ℝ) * C₃) * (P.ell : ℝ) * (lam : ℝ) *
        lg (n : ℝ) ^ (p₁ + 2) := by
    rw [Nat.cast_add, anb_boOf_full, Nat.cast_sum]
    have e : (P.ell : ℝ) * (C₂ * ((d : ℝ) / lg (n : ℝ) ^ 8) +
        C₃ * ((lam + P.ell + 1 : ℕ) : ℝ) * lg (n : ℝ) ^ p₁) =
        (P.ell : ℝ) * (C₂ * ((d : ℝ) / lg (n : ℝ) ^ 8)) +
        (P.ell : ℝ) * (C₃ * ((lam + P.ell + 1 : ℕ) : ℝ) * lg (n : ℝ) ^ p₁) := by ring
    have e2 : (11 * ((4 * C' + 1 : ℕ) : ℝ) * C₃) * (P.ell : ℝ) * (lam : ℝ) *
        lg (n : ℝ) ^ (p₁ + 2) =
        11 * ((4 * C' + 1 : ℕ) : ℝ) * C₃ * (P.ell : ℝ) * (lam : ℝ) * lg (n : ℝ) ^ (p₁ + 2) := by
      ring
    linarith
  have key := length_bound C₁ C₂ (11 * ((4 * C' + 1 : ℕ) : ℝ) * C₃) K63 K23 _ (p₁ + 2)
    (4 * C' + 1) n d lam P.w P.ell ((boOf Ms P.ell + R : ℕ) : ℝ) (R : ℝ) S hC₁ hC₂
    (by positivity) hK63 hK23 (Nat.cast_nonneg _) le_rfl hn hd hdn hell hw hS' hM hCR hdw
  have hp : p₁ + 2 + 2 = p₁ + 4 := by omega
  rw [hp] at key
  exact key
theorem anb_lg_pow_le_exp {n : ℕ} (hn : 2 ≤ n) (m : ℕ) :
    lg (n : ℝ) ^ m ≤ Real.exp m * Real.exp (m * lg (lg (n : ℝ)) ^ 2) := by
  have hx : 0 < lg (n : ℝ) := lt_of_lt_of_le one_pos (one_le_lg hn)
  have hy0 : 0 ≤ lg (lg (n : ℝ)) := lg_lg_nonneg hn
  have hl0 : 0 ≤ Real.log (lg (n : ℝ)) := Real.log_nonneg (one_le_lg hn)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2' : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (x := 2) (by norm_num); linarith
  have hy : lg (lg (n : ℝ)) * Real.log 2 = Real.log (lg (n : ℝ)) := by
    show Real.log (lg (n : ℝ)) / Real.log 2 * Real.log 2 = _
    exact div_mul_cancel₀ _ (ne_of_gt h2)
  have hlog : Real.log (lg (n : ℝ)) ≤ lg (lg (n : ℝ)) := by nlinarith
  have hyy : lg (lg (n : ℝ)) ≤ 1 + lg (lg (n : ℝ)) ^ 2 := by
    nlinarith [sq_nonneg (lg (lg (n : ℝ)) - 1)]
  calc lg (n : ℝ) ^ m = Real.exp (m * Real.log (lg (n : ℝ))) := by
        rw [Real.exp_nat_mul, Real.exp_log hx]
    _ ≤ Real.exp (m * (1 + lg (lg (n : ℝ)) ^ 2)) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hlog.trans hyy) (Nat.cast_nonneg m))
    _ = Real.exp m * Real.exp (m * lg (lg (n : ℝ)) ^ 2) := by
        rw [← Real.exp_add]; ring_nf
theorem anb_time_arith (Kd c d E G Z ell B fU fD fP fUC fDC res : ℝ)
    (hKd : 0 ≤ Kd) (hc : 1 ≤ c) (hd : 1 ≤ d) (hE : 1 ≤ E) (hG : 1 ≤ G) (hZG : Z ≤ G)
    (hell0 : 0 ≤ ell) (hell : ell ≤ Z) (hB0 : 0 ≤ B) (hB1 : B + 1 ≤ Z) (hres : res ≤ d * Z)
    (hfU0 : 0 ≤ fU) (hfD0 : 0 ≤ fD) (hfP0 : 0 ≤ fP) (hfUC0 : 0 ≤ fUC)
    (hU : fU + 1 ≤ c * G) (hD : fD ≤ c * d * E) (hP : fP + ell + B + 1 ≤ 3 * c * G)
    (hUC : fUC + 1 ≤ c * G) (hDC : fDC ≤ 2 * c * d * G) :
    Kd * (ell * (d * (fU + 1) + fD + d + 1) + (B + 1) * (d * (fP + ell + B + 1)) +
      d * B * (fUC + 1) + fDC + res + d * B + 1) + 64 ≤ (13 * c * Kd + 64) * (d * E * G ^ 2) := by
  have hc0 : 0 ≤ c := by linarith
  have hd0 : 0 ≤ d := by linarith
  have hG0 : 0 ≤ G := by linarith
  have hE0 : 0 ≤ E := by linarith
  have hcd : 1 ≤ c * d := one_le_mul_one_le hc hd
  have hcdE : 1 ≤ c * d * E := one_le_mul_one_le hcd hE
  have hQ1 : 1 ≤ c * d * E * G := one_le_mul_one_le hcdE hG
  have hQ0 : 0 ≤ c * d * E * G := by linarith
  have hcdG : c * d * G ≤ c * d * E * G := by
    have h := mul_le_mul_of_nonneg_left hE (by positivity : (0 : ℝ) ≤ c * d * G)
    linarith [show c * d * G * E = c * d * E * G by ring]
  have hdG : d * G ≤ c * d * G := by
    have h := mul_le_mul_of_nonneg_right hc (by positivity : (0 : ℝ) ≤ d * G)
    linarith [show c * (d * G) = c * d * G by ring]
  have hd1G : d ≤ d * G := by
    have h := mul_le_mul_of_nonneg_left hG hd0
    linarith
  have hfD : fD ≤ c * d * E * G := by
    have h := mul_le_mul_of_nonneg_left hG (by positivity : (0 : ℝ) ≤ c * d * E)
    linarith
  have hfU : d * (fU + 1) ≤ c * d * E * G := by
    have h := mul_le_mul_of_nonneg_left hU hd0
    linarith [show d * (c * G) = c * d * G by ring]
  have hin1 : d * (fU + 1) + fD + d + 1 ≤ 4 * (c * d * E * G) := by linarith
  have hin1' : 0 ≤ d * (fU + 1) + fD + d + 1 := by positivity
  have hT1 : ell * (d * (fU + 1) + fD + d + 1) ≤ G * (4 * (c * d * E * G)) :=
    mul_le_mul (hell.trans hZG) hin1 hin1' hG0
  have hin2 : d * (fP + ell + B + 1) ≤ 3 * (c * d * E * G) := by
    have h := mul_le_mul_of_nonneg_left hP hd0
    linarith [show d * (3 * c * G) = 3 * (c * d * G) by ring]
  have hin2' : 0 ≤ d * (fP + ell + B + 1) := by positivity
  have hT2 : (B + 1) * (d * (fP + ell + B + 1)) ≤ G * (3 * (c * d * E * G)) :=
    mul_le_mul (hB1.trans hZG) hin2 hin2' hG0
  have hin3 : d * (fUC + 1) ≤ c * d * E * G := by
    have h := mul_le_mul_of_nonneg_left hUC hd0
    linarith [show d * (c * G) = c * d * G by ring]
  have hB : B ≤ G := by linarith
  have hT3 : d * B * (fUC + 1) ≤ G * (c * d * E * G) := by
    have h := mul_le_mul hB hin3 (by positivity) hG0
    linarith [show B * (d * (fUC + 1)) = d * B * (fUC + 1) by ring]
  have hGQ : c * d * E * G ≤ G * (c * d * E * G) := by
    have h := mul_le_mul_of_nonneg_right hG hQ0
    linarith
  have hdZ : d * Z ≤ d * G := mul_le_mul_of_nonneg_left hZG hd0
  have hdB : d * B ≤ d * G := mul_le_mul_of_nonneg_left hB hd0
  have hsum : ell * (d * (fU + 1) + fD + d + 1) + (B + 1) * (d * (fP + ell + B + 1)) +
      d * B * (fUC + 1) + fDC + res + d * B + 1 ≤ 13 * (G * (c * d * E * G)) := by
    linarith
  have hfin1 : Kd * (ell * (d * (fU + 1) + fD + d + 1) + (B + 1) * (d * (fP + ell + B + 1)) +
      d * B * (fUC + 1) + fDC + res + d * B + 1) ≤ Kd * (13 * (G * (c * d * E * G))) :=
    mul_le_mul_of_nonneg_left hsum hKd
  have hdEG : 1 ≤ d * E * G ^ 2 := by
    have h1 : 1 ≤ d * E := one_le_mul_one_le hd hE
    have h2 : 1 ≤ G ^ 2 := one_le_sq hG
    exact one_le_mul_one_le h1 h2
  have e : (13 * c * Kd + 64) * (d * E * G ^ 2) =
      Kd * (13 * (G * (c * d * E * G))) + 64 * (d * E * G ^ 2) := by ring
  linarith
theorem anb_dec2Bound_eq (Kd : ℕ) (Cd5 Cu5 K21 K23 : ℝ) (pu5 p21 : ℕ)
    {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F] (E : RAMEnv) (D : M2 F)
    (hch : ∀ s : Fin D.P.ell, (tplAt E.det (kapChild s.val)).fuelUp = fuUp5 Cu5 pu5 D.P.n ∧
        (tplAt E.det (kapChild s.val)).fuelDec = fuDec5 Cd5 D.P.n D.P.d)
    (hpin : ∀ i ≤ D.P.B, (tplAt E.det (kapPin D.P.ell i)).fuelDec = fuPin K21 p21 D.P.B D.P.w)
    (hcrU : (tplAt E.det (kapCR D.P.ell D.P.B)).fuelUp = fuUpCR K23 D.P.n)
    (hcrD : (tplAt E.det (kapCR D.P.ell D.P.B)).fuelDec = fuDecCR K23 D.P.n D.P.resid) :
    dec2Bound E D Kd = Kd * (D.P.ell * (D.P.d * (fuUp5 Cu5 pu5 D.P.n + 1) +
      fuDec5 Cd5 D.P.n D.P.d + D.P.d + 1) +
      (D.P.B + 1) * (D.P.d * (fuPin K21 p21 D.P.B D.P.w + D.P.ell + D.P.B + 1)) +
      D.P.d * D.P.B * (fuUpCR K23 D.P.n + 1) + fuDecCR K23 D.P.n D.P.resid + D.P.resid +
      D.P.d * D.P.B + 1) := by
  have h1 : ∀ s : Fin D.P.ell, (tplAt E.det (kapChild s.val)).fuelUp = fuUp5 Cu5 pu5 D.P.n :=
    fun s => (hch s).1
  have h2 : ∀ s : Fin D.P.ell, (tplAt E.det (kapChild s.val)).fuelDec = fuDec5 Cd5 D.P.n D.P.d :=
    fun s => (hch s).2
  have h3 : ∑ i ∈ range (D.P.B + 1),
      D.P.d * ((tplAt E.det (kapPin D.P.ell i)).fuelDec + D.P.ell + D.P.B + 1) =
      (D.P.B + 1) * (D.P.d * (fuPin K21 p21 D.P.B D.P.w + D.P.ell + D.P.B + 1)) := by
    rw [Finset.sum_congr rfl
      (g := fun _ => D.P.d * (fuPin K21 p21 D.P.B D.P.w + D.P.ell + D.P.B + 1))
      (fun i hi => by rw [hpin i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]),
      Finset.sum_const, Finset.card_range, smul_eq_mul]
  unfold dec2Bound
  rw [h3, hcrU, hcrD]
  simp only [h1, h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
theorem anb_time_core (Kd Cd5 Cu5 K21 K23 C' x E' d ell B w l2 lr res fU fD fP fUC fDC
    c c0 Z G : ℝ) (pu5 p21 g : ℕ)
    (hc : c = Cu5 + Cd5 + K21 * 2 ^ p21 + K23 + 1) (hc0 : c0 = 9 * (4 * C' + 1) + 4)
    (hg : g = pu5 + p21 + 3) (hZ : Z = c0 * x ^ 2) (hG : G = Z ^ g)
    (hKd : 0 ≤ Kd) (hCd5 : 0 < Cd5) (hCu5 : 0 < Cu5) (hK21 : 0 < K21) (hK23 : 0 < K23)
    (hC'0 : 0 ≤ C') (hx1 : 1 ≤ x) (hE1 : 1 ≤ E') (hd1 : 1 ≤ d)
    (hell0 : 0 ≤ ell) (hell : ell ≤ (4 * C' + 1) * (x + 2) ^ 2) (hB0 : 0 ≤ B) (hBl : B ≤ ell)
    (hw0 : 0 ≤ w) (hw : w ≤ x + 2) (hl20 : 0 ≤ l2) (hl2 : l2 ≤ 3 * x) (hlr0 : 0 ≤ lr)
    (hlr : lr ≤ l2) (hres : res ≤ d * (B + 1))
    (hfU0 : 0 ≤ fU) (hfU : fU ≤ Cu5 * x ^ pu5) (hfD0 : 0 ≤ fD) (hfD : fD ≤ Cd5 * d * E')
    (hfP0 : 0 ≤ fP) (hfP : fP ≤ K21 * (B + w + 1) ^ p21) (hfUC0 : 0 ≤ fUC)
    (hfUC : fUC ≤ K23 * l2 ^ 2) (hfDC : fDC ≤ K23 * max 1 (res * lr * l2)) :
    Kd * (ell * (d * (fU + 1) + fD + d + 1) + (B + 1) * (d * (fP + ell + B + 1)) +
      d * B * (fUC + 1) + fDC + res + d * B + 1) + 64 ≤ (13 * c * Kd + 64) * (d * E' * G ^ 2) := by
  have h2p : 0 ≤ K21 * 2 ^ p21 := mul_nonneg hK21.le (pow_nonneg (by norm_num) _)
  have hc1 : 1 ≤ c := by rw [hc]; linarith
  have hc04 : 4 ≤ c0 := by rw [hc0]; linarith
  have hx0 : 0 ≤ x := by linarith
  have hx2 : 1 ≤ x ^ 2 := one_le_sq hx1
  have hxx : x ≤ x ^ 2 := by nlinarith
  have hZ1 : 1 ≤ Z := by rw [hZ]; nlinarith
  have hZ0 : 0 ≤ Z := by linarith
  have h9 : (x + 2) ^ 2 ≤ 9 * x ^ 2 := sq_add_two_sq_le hx1
  have hc'1 : 0 ≤ 4 * C' + 1 := by linarith
  have hellZ' : ell ≤ 9 * (4 * C' + 1) * x ^ 2 := by
    have h := mul_le_mul_of_nonneg_left h9 hc'1
    linarith
  have hq : 0 ≤ (4 * C' + 1) * x ^ 2 := mul_nonneg hc'1 (by linarith)
  have hZe : Z = 9 * ((4 * C' + 1) * x ^ 2) + 4 * x ^ 2 := by rw [hZ, hc0]; ring
  have hellZ : ell ≤ Z := by linarith
  have hB1Z : B + 1 ≤ Z := by linarith
  have h3x : 3 * x ≤ Z := by linarith
  have hwZ : w ≤ Z := by linarith
  have hl2Z : l2 ≤ Z := by linarith
  have hpowG : ∀ k, k ≤ g → Z ^ k ≤ G := fun k hk => by rw [hG]; exact pow_le_pow_right₀ hZ1 hk
  have hG1 : 1 ≤ G := by rw [hG]; exact one_le_pow₀ hZ1
  have hZG : Z ≤ G := by
    have := hpowG 1 (by omega); simpa using this
  have hG0 : 0 ≤ G := by linarith
  have hU : fU + 1 ≤ c * G := by
    have h2 : x ^ pu5 ≤ Z ^ pu5 := pow_le_pow_left₀ hx0 (by linarith) _
    have h3 : Z ^ pu5 ≤ G := hpowG _ (by omega)
    have h4 : Cu5 * x ^ pu5 ≤ Cu5 * G := mul_le_mul_of_nonneg_left (h2.trans h3) hCu5.le
    have e : c * G = Cu5 * G + G + (Cd5 + K21 * 2 ^ p21 + K23) * G := by rw [hc]; ring
    have : 0 ≤ (Cd5 + K21 * 2 ^ p21 + K23) * G := mul_nonneg (by linarith) hG0
    linarith
  have hD : fD ≤ c * d * E' := by
    have h2 : Cd5 ≤ c := by rw [hc]; linarith
    have h3 : Cd5 * d * E' ≤ c * d * E' :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (by linarith)) (by linarith)
    linarith
  have hP : fP + ell + B + 1 ≤ 3 * c * G := by
    have h2 : (B + w + 1) ^ p21 ≤ (2 * Z) ^ p21 :=
      pow_le_pow_left₀ (by linarith) (by linarith) _
    rw [mul_pow] at h2
    have h4 : Z ^ p21 ≤ G := hpowG _ (by omega)
    have h6 : (B + w + 1) ^ p21 ≤ 2 ^ p21 * G :=
      h2.trans (mul_le_mul_of_nonneg_left h4 (pow_nonneg (by norm_num) _))
    have h5 : K21 * (B + w + 1) ^ p21 ≤ K21 * 2 ^ p21 * G := by
      calc K21 * (B + w + 1) ^ p21 ≤ K21 * (2 ^ p21 * G) :=
            mul_le_mul_of_nonneg_left h6 hK21.le
        _ = K21 * 2 ^ p21 * G := by ring
    have e : 3 * c * G = 3 * (K21 * 2 ^ p21) * G + 3 * G +
        3 * (Cu5 + Cd5 + K23) * G := by rw [hc]; ring
    have : 0 ≤ 3 * (Cu5 + Cd5 + K23) * G := mul_nonneg (by linarith) hG0
    have : 0 ≤ K21 * 2 ^ p21 * G := mul_nonneg h2p hG0
    linarith
  have hUC : fUC + 1 ≤ c * G := by
    have h2 : l2 ^ 2 ≤ Z ^ 2 := pow_le_pow_left₀ hl20 hl2Z _
    have h3 : Z ^ 2 ≤ G := hpowG _ (by omega)
    have h4 : K23 * l2 ^ 2 ≤ K23 * G := mul_le_mul_of_nonneg_left (h2.trans h3) hK23.le
    have e : c * G = K23 * G + G + (Cu5 + Cd5 + K21 * 2 ^ p21) * G := by rw [hc]; ring
    have : 0 ≤ (Cu5 + Cd5 + K21 * 2 ^ p21) * G := mul_nonneg (by linarith) hG0
    linarith
  have hd0 : 0 ≤ d := by linarith
  have hresZ : res ≤ d * Z := by
    have h2 : d * (B + 1) ≤ d * Z := mul_le_mul_of_nonneg_left hB1Z hd0
    linarith
  have hDC : fDC ≤ 2 * c * d * G := by
    have hprod : res * lr * l2 ≤ (d * Z) * Z * Z :=
      mul_le_mul (mul_le_mul hresZ (hlr.trans hl2Z) hlr0 (by positivity)) hl2Z hl20
        (by positivity)
    have hZ3 : Z ^ 3 ≤ G := hpowG _ (by omega)
    have hdG : (d * Z) * Z * Z ≤ d * G := by
      have : (d * Z) * Z * Z = d * Z ^ 3 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left hZ3 hd0
    have hdG1 : (1 : ℝ) ≤ d * G := one_le_mul_one_le hd1 hG1
    have hmax : max 1 (res * lr * l2) ≤ d * G := max_le hdG1 (hprod.trans hdG)
    have h2 : K23 * max 1 (res * lr * l2) ≤ K23 * (d * G) := mul_le_mul_of_nonneg_left hmax hK23.le
    have h3 : K23 ≤ 2 * c := by rw [hc]; linarith
    have h4 : K23 * (d * G) ≤ 2 * c * (d * G) :=
      mul_le_mul_of_nonneg_right h3 (mul_nonneg hd0 hG0)
    have e : 2 * c * (d * G) = 2 * c * d * G := by ring
    linarith
  exact anb_time_arith Kd c d E' G Z ell B fU fD fP fUC fDC res hKd hc1 hd1 hE1 hG1 hZG hell0
    hellZ hB0 hB1Z hresZ hfU0 hfD0 hfP0 hfUC0 hU hD hP hUC hDC
theorem anb_time_exp (n : ℕ) (hn : 2 ≤ n) (Cd5 k d c0 : ℝ) (g : ℕ) (hk : 0 ≤ k) (hd : 0 ≤ d)
    (hc0 : 0 ≤ c0) :
    k * (d * Real.exp (Cd5 * lg (lg (n : ℝ)) ^ 2) * ((c0 * lg (n : ℝ) ^ 2) ^ g) ^ 2) ≤
      k * c0 ^ (2 * g) * Real.exp ((4 * g : ℕ) : ℝ) * d *
        Real.exp ((Cd5 + ((4 * g : ℕ) : ℝ)) * lg (lg (n : ℝ)) ^ 2) := by
  have hGsq : ((c0 * lg (n : ℝ) ^ 2) ^ g) ^ 2 = c0 ^ (2 * g) * lg (n : ℝ) ^ (4 * g) := by
    rw [← pow_mul, mul_pow, ← pow_mul]
    ring_nf
  have hx4 := anb_lg_pow_le_exp hn (4 * g)
  rw [hGsq]
  have hc0p : 0 ≤ c0 ^ (2 * g) := pow_nonneg hc0 _
  have h1 : d * Real.exp (Cd5 * lg (lg (n : ℝ)) ^ 2) * (c0 ^ (2 * g) * lg (n : ℝ) ^ (4 * g)) ≤
      d * Real.exp (Cd5 * lg (lg (n : ℝ)) ^ 2) * (c0 ^ (2 * g) *
        (Real.exp ((4 * g : ℕ) : ℝ) * Real.exp (((4 * g : ℕ) : ℝ) * lg (lg (n : ℝ)) ^ 2))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx4 hc0p) (by positivity)
  have h2 := mul_le_mul_of_nonneg_left h1 hk
  have e : Real.exp ((Cd5 + ((4 * g : ℕ) : ℝ)) * lg (lg (n : ℝ)) ^ 2) =
      Real.exp (Cd5 * lg (lg (n : ℝ)) ^ 2) *
        Real.exp (((4 * g : ℕ) : ℝ) * lg (lg (n : ℝ)) ^ 2) := by
    rw [← Real.exp_add]; ring_nf
  rw [e]
  calc k * (d * Real.exp (Cd5 * lg (lg (n : ℝ)) ^ 2) * (c0 ^ (2 * g) * lg (n : ℝ) ^ (4 * g)))
      ≤ k * (d * Real.exp (Cd5 * lg (lg (n : ℝ)) ^ 2) * (c0 ^ (2 * g) *
        (Real.exp ((4 * g : ℕ) : ℝ) * Real.exp (((4 * g : ℕ) : ℝ) * lg (lg (n : ℝ)) ^ 2)))) := h2
    _ = _ := by ring
theorem time2_num (Kd : ℕ) (Cd5 Cu5 K21 K23 : ℝ) (pu5 p21 C' : ℕ) (hCd5 : 0 < Cd5)
    (hCu5 : 0 < Cu5) (hK21 : 0 < K21) (hK23 : 0 < K23) :
    ∃ Cd : ℝ, 0 < Cd ∧
      ∀ {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F] (E : RAMEnv) (D : M2 F),
      D.P.A = 10 → D.P.C' = C' → D.P.Args → D.P.RowColumnRegime →
      (∀ s : Fin D.P.ell, (tplAt E.det (kapChild s.val)).fuelUp = fuUp5 Cu5 pu5 D.P.n ∧
        (tplAt E.det (kapChild s.val)).fuelDec = fuDec5 Cd5 D.P.n D.P.d) →
      (∀ i ≤ D.P.B, (tplAt E.det (kapPin D.P.ell i)).fuelDec = fuPin K21 p21 D.P.B D.P.w) →
      (tplAt E.det (kapCR D.P.ell D.P.B)).fuelUp = fuUpCR K23 D.P.n →
      (tplAt E.det (kapCR D.P.ell D.P.B)).fuelDec = fuDecCR K23 D.P.n D.P.resid →
      (dec2Bound E D Kd : ℝ) + 64 ≤ Cd * D.P.d * Real.exp (Cd * lg (lg D.P.n) ^ 2) := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = Cu5 + Cd5 + K21 * 2 ^ p21 + K23 + 1 := ⟨_, rfl⟩
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℝ, c0 = 9 * (4 * (C' : ℝ) + 1) + 4 := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℕ, g = pu5 + p21 + 3 := ⟨_, rfl⟩
  have hC'0 : (0 : ℝ) ≤ (C' : ℝ) := Nat.cast_nonneg _
  have h2p : 0 ≤ K21 * 2 ^ p21 := mul_nonneg hK21.le (pow_nonneg (by norm_num) _)
  have hc1 : 0 ≤ c := by rw [hc]; linarith
  have hc00 : 0 ≤ c0 := by rw [hc0]; linarith
  have hKd0 : (0 : ℝ) ≤ (Kd : ℝ) := Nat.cast_nonneg _
  have hk : 0 ≤ 13 * c * (Kd : ℝ) + 64 := by positivity
  obtain ⟨Ks, hKs⟩ : ∃ Ks : ℝ,
      Ks = (13 * c * Kd + 64) * c0 ^ (2 * g) * Real.exp ((4 * g : ℕ) : ℝ) := ⟨_, rfl⟩
  have hKs0 : 0 ≤ Ks := by rw [hKs]; positivity
  have hpos : 0 < Cd5 + ((4 * g : ℕ) : ℝ) := by
    have : (0 : ℝ) ≤ ((4 * g : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  refine ⟨max Ks (Cd5 + ((4 * g : ℕ) : ℝ)), lt_max_of_lt_right hpos, ?_⟩
  intro F _ _ _ E D hA hC' hargs hreg hch hpin hcrU hcrD
  have hd2 : 2 ≤ D.P.d := hargs.1
  have hdn' : D.P.d ≤ D.P.n := hargs.2.1
  have hn : 2 ≤ D.P.n := le_trans hd2 hdn'
  have hd : 1 ≤ D.P.d := by omega
  have hdn : 2 * D.P.d ≤ D.P.n := by
    have h := hreg.1
    have h' : ((2 * D.P.d : ℕ) : ℝ) < (D.P.n : ℝ) := by push_cast; linarith
    exact_mod_cast h'.le
  have hx1 : 1 ≤ lg (D.P.n : ℝ) := one_le_lg hn
  have hw1 : 1 ≤ D.P.w := w_pos D.P hargs hn
  have hwle : (D.P.w : ℝ) ≤ lg (D.P.n : ℝ) + 2 := w_le_lgn D.P hn hd hdn
  have hell0 : (D.P.ell : ℝ) ≤ (4 * (D.P.C' : ℝ) + 1) * (lg (D.P.n : ℝ) + 2) ^ 2 :=
    ell_le_C D.P hn hd hdn
  rw [hC'] at hell0
  have hBl : D.P.B ≤ D.P.ell := by
    show D.P.B ≤ D.P.B * D.P.w
    exact Nat.le_mul_of_pos_right _ hw1
  have hBr : (D.P.B : ℝ) ≤ D.P.ell := by exact_mod_cast hBl
  have hres : D.P.resid ≤ D.P.d * (D.P.B + 1) := le_trans (min_le_right _ _) (min_le_left _ _)
  have hresr : (D.P.resid : ℝ) ≤ D.P.d * ((D.P.B : ℝ) + 1) := by exact_mod_cast hres
  have hresn0 : D.P.resid ≤ D.P.n := min_le_left _ _
  have hresn : (D.P.resid : ℝ) ≤ D.P.n := by exact_mod_cast hresn0
  have hn0 : (0 : ℝ) ≤ D.P.n := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ D.P.resid := Nat.cast_nonneg _
  have hl2 : lg ((D.P.n : ℝ) + 2) ≤ 3 * lg (D.P.n : ℝ) := by
    have hn1 : (1 : ℝ) ≤ (D.P.n : ℝ) := by exact_mod_cast (by omega : 1 ≤ D.P.n)
    have h2n : (D.P.n : ℝ) + 2 ≤ 4 * (D.P.n : ℝ) := by linarith
    have hle : lg ((D.P.n : ℝ) + 2) ≤ lg (4 * (D.P.n : ℝ)) := lg_mono (by linarith) h2n
    have h4 : lg (4 * (D.P.n : ℝ)) = 2 + lg (D.P.n : ℝ) := by
      rw [lg_mul (by norm_num) (by linarith),
        show lg (4 : ℝ) = 2 from by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, lg_pow (by norm_num) 2, lg_two]; norm_num]
    linarith
  have hl20 : 0 ≤ lg ((D.P.n : ℝ) + 2) := lg_nonneg (by linarith)
  have hlr0 : 0 ≤ lg ((D.P.resid : ℝ) + 2) := lg_nonneg (by linarith)
  have hlr : lg ((D.P.resid : ℝ) + 2) ≤ lg ((D.P.n : ℝ) + 2) := lg_mono (by linarith) (by linarith)
  have hE1 : 1 ≤ Real.exp (Cd5 * lg (lg (D.P.n : ℝ)) ^ 2) :=
    Real.one_le_exp (mul_nonneg hCd5.le (sq_nonneg _))
  have hdr1 : (1 : ℝ) ≤ D.P.d := by exact_mod_cast hd
  have hfU : (fuUp5 Cu5 pu5 D.P.n : ℝ) ≤ Cu5 * lg (D.P.n : ℝ) ^ pu5 :=
    Nat.floor_le (mul_nonneg hCu5.le (pow_nonneg (by linarith) _))
  have hfD : (fuDec5 Cd5 D.P.n D.P.d : ℝ) ≤
      Cd5 * D.P.d * Real.exp (Cd5 * lg (lg (D.P.n : ℝ)) ^ 2) :=
    Nat.floor_le (by positivity)
  have hfP : (fuPin K21 p21 D.P.B D.P.w : ℝ) ≤ K21 * ((D.P.B : ℝ) + D.P.w + 1) ^ p21 :=
    Nat.floor_le (by positivity)
  have hfUC : (fuUpCR K23 D.P.n : ℝ) ≤ K23 * lg ((D.P.n : ℝ) + 2) ^ 2 :=
    Nat.floor_le (mul_nonneg hK23.le (sq_nonneg _))
  have hfDC : (fuDecCR K23 D.P.n D.P.resid : ℝ) ≤
      K23 * max 1 ((D.P.resid : ℝ) * lg ((D.P.resid : ℝ) + 2) * lg ((D.P.n : ℝ) + 2)) :=
    Nat.floor_le (mul_nonneg hK23.le (le_trans zero_le_one (le_max_left _ _)))
  have hEq := anb_dec2Bound_eq Kd Cd5 Cu5 K21 K23 pu5 p21 E D hch hpin hcrU hcrD
  have hR : (dec2Bound E D Kd : ℝ) = (Kd : ℝ) * ((D.P.ell : ℝ) * ((D.P.d : ℝ) *
      ((fuUp5 Cu5 pu5 D.P.n : ℝ) + 1) + (fuDec5 Cd5 D.P.n D.P.d : ℝ) + D.P.d + 1) +
      ((D.P.B : ℝ) + 1) * ((D.P.d : ℝ) * ((fuPin K21 p21 D.P.B D.P.w : ℝ) + D.P.ell + D.P.B + 1)) +
      (D.P.d : ℝ) * D.P.B * ((fuUpCR K23 D.P.n : ℝ) + 1) + (fuDecCR K23 D.P.n D.P.resid : ℝ) +
      D.P.resid + (D.P.d : ℝ) * D.P.B + 1) := by
    rw [hEq]; push_cast; ring
  have hmain := anb_time_core (Kd : ℝ) Cd5 Cu5 K21 K23 (C' : ℝ) (lg (D.P.n : ℝ))
    (Real.exp (Cd5 * lg (lg (D.P.n : ℝ)) ^ 2)) (D.P.d : ℝ) (D.P.ell : ℝ) (D.P.B : ℝ) (D.P.w : ℝ)
    (lg ((D.P.n : ℝ) + 2)) (lg ((D.P.resid : ℝ) + 2)) (D.P.resid : ℝ)
    (fuUp5 Cu5 pu5 D.P.n : ℝ) (fuDec5 Cd5 D.P.n D.P.d : ℝ) (fuPin K21 p21 D.P.B D.P.w : ℝ)
    (fuUpCR K23 D.P.n : ℝ) (fuDecCR K23 D.P.n D.P.resid : ℝ) c c0
    (c0 * lg (D.P.n : ℝ) ^ 2) ((c0 * lg (D.P.n : ℝ) ^ 2) ^ g) pu5 p21 g hc hc0 hg rfl rfl
    hKd0 hCd5 hCu5 hK21 hK23 hC'0 hx1 hE1 hdr1 (Nat.cast_nonneg _) hell0 (Nat.cast_nonneg _) hBr
    (Nat.cast_nonneg _) hwle hl20 hl2 hlr0 hlr hresr (Nat.cast_nonneg _) hfU
    (Nat.cast_nonneg _) hfD (Nat.cast_nonneg _) hfP (Nat.cast_nonneg _) hfUC hfDC
  rw [← hR] at hmain
  have hstep := anb_time_exp D.P.n hn Cd5 (13 * c * Kd + 64) (D.P.d : ℝ) c0 g hk
    (by linarith) hc00
  rw [← hKs] at hstep
  have hfinal : Ks * D.P.d * Real.exp ((Cd5 + ((4 * g : ℕ) : ℝ)) * lg (lg (D.P.n : ℝ)) ^ 2) ≤
      max Ks (Cd5 + ((4 * g : ℕ) : ℝ)) * D.P.d *
        Real.exp (max Ks (Cd5 + ((4 * g : ℕ) : ℝ)) * lg (lg (D.P.n : ℝ)) ^ 2) := by
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    · exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
    · exact (Real.exp_pos _).le
    · exact mul_nonneg (le_trans hKs0 (le_max_left _ _)) (by linarith)
  linarith
end LinearSetReconciliation327.Main.Z
end


