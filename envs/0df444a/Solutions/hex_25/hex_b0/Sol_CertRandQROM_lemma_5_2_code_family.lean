-- Prove2me | solution 1 for CertRandQROM.lemma_5_2_code_family
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:14:25.200483+00:00
-- url     : https://prove2.me/submissions/dfa803c8-9371-422d-9072-eb184ce460ae

import Mathlib
import Definitions.hex_84.hex_25.Def_CertRandQROM_code
import Definitions.hex_46.hex_2c.Def_TFNPRom_IsListRecoverable
import Theorems.hex_67.hex_73.Thm_TFNPRom_fact_2

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CertRandQROM
open Filter

namespace Lemma52Proof

/-- `n(λ) = 2^{⌊log λ⌋} − 1` for `λ ≥ 2`. -/
lemma nPar_eq (F : ℕ → Type) [∀ l, Fintype (F l)]
    (hF : ∀ l, 2 ≤ l → Fintype.card (F l) = 2 ^ (2 * Nat.log 2 l)) (l : ℕ) (hl : 2 ≤ l) :
    nPar F l = 2 ^ Nat.log 2 l - 1 := by
  unfold nPar NPar mPar
  rw [hF l hl]
  set k := Nat.log 2 l
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h2 : 2 ^ (2 * k) - 1 = (2 ^ k - 1) * (2 ^ k + 1) := by
    have e : 2 ^ (2 * k) = 2 ^ k * 2 ^ k := by rw [two_mul, pow_add]
    have h3 : 1 ≤ 2 ^ k * 2 ^ k := Nat.one_le_iff_ne_zero.mpr (by positivity)
    rw [e]
    zify [h1, h3]
    ring
  rw [h2, Nat.mul_div_cancel _ (by positivity)]

lemma log_bounds (l : ℕ) (hl : 1 ≤ l) :
    2 ^ Nat.log 2 l ≤ l ∧ l < 2 * 2 ^ Nat.log 2 l := by
  constructor
  · exact Nat.pow_log_le_self 2 (by omega)
  · have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) l
    rw [pow_succ] at this
    linarith

/-- Membership in the folded Reed–Solomon code. -/
lemma mem_code_iff (F : ℕ → Type) [∀ l, Field (F l)] [∀ l, Fintype (F l)]
    [∀ l, DecidableEq (F l)] (γ : ∀ l, F l) (l : ℕ) (x : Fin (nPar F l) → Alph F l) :
    x ∈ code F γ l ↔ ∃ c ∈ TFNPRom.reedSolomon (γ l) (kPar F l),
      TFNPRom.foldBlocks (mPar l) c = x := by
  unfold code TFNPRom.foldedRS
  exact Finset.mem_image

lemma mem_rs_iff {K : Type} [Field K] [Fintype K] (γ : K) (d : ℕ)
    (c : Fin (Fintype.card K - 1) → K) :
    c ∈ TFNPRom.reedSolomon γ d ↔
      ∃ f : Polynomial K, f.natDegree ≤ d ∧ ∀ i : Fin (Fintype.card K - 1), c i = f.eval (γ ^ (i : ℕ)) := by
  unfold TFNPRom.reedSolomon
  simp

/-- Item (header): the codes are linear. -/
lemma code_linear (F : ℕ → Type) [∀ l, Field (F l)] [∀ l, Fintype (F l)]
    [∀ l, DecidableEq (F l)] (γ : ∀ l, F l) (l : ℕ) :
    0 ∈ code F γ l ∧ (∀ x ∈ code F γ l, ∀ y ∈ code F γ l, x + y ∈ code F γ l) ∧
      ∀ a : F l, ∀ x ∈ code F γ l, a • x ∈ code F γ l := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_code_iff]
    refine ⟨0, ?_, ?_⟩
    · rw [mem_rs_iff]
      exact ⟨0, by simp, fun i => by simp⟩
    · funext b j
      rfl
  · intro x hx y hy
    rw [mem_code_iff] at hx hy ⊢
    obtain ⟨c₁, hc₁, rfl⟩ := hx
    obtain ⟨c₂, hc₂, rfl⟩ := hy
    rw [mem_rs_iff] at hc₁ hc₂
    obtain ⟨f₁, hf₁, he₁⟩ := hc₁
    obtain ⟨f₂, hf₂, he₂⟩ := hc₂
    refine ⟨c₁ + c₂, ?_, ?_⟩
    · rw [mem_rs_iff]
      refine ⟨f₁ + f₂, (Polynomial.natDegree_add_le _ _).trans (max_le hf₁ hf₂), fun i => ?_⟩
      rw [Pi.add_apply, he₁, he₂, Polynomial.eval_add]
    · funext b j
      rfl
  · intro a x hx
    rw [mem_code_iff] at hx ⊢
    obtain ⟨c₁, hc₁, rfl⟩ := hx
    rw [mem_rs_iff] at hc₁
    obtain ⟨f₁, hf₁, he₁⟩ := hc₁
    refine ⟨a • c₁, ?_, ?_⟩
    · rw [mem_rs_iff]
      refine ⟨Polynomial.C a * f₁, (Polynomial.natDegree_C_mul_le _ _).trans hf₁, fun i => ?_⟩
      rw [Pi.smul_apply, he₁, Polynomial.eval_mul, Polynomial.eval_C, smul_eq_mul]
    · funext b j
      rfl

/-- `n = Θ(λ)`. -/
lemma nPar_theta (F : ℕ → Type) [∀ l, Fintype (F l)]
    (hF : ∀ l, 2 ≤ l → Fintype.card (F l) = 2 ^ (2 * Nat.log 2 l)) (l : ℕ) (hl : 4 ≤ l) :
    (1 / 4 : ℝ) * l ≤ nPar F l ∧ (nPar F l : ℝ) ≤ 1 * l := by
  rw [nPar_eq F hF l (by omega)]
  obtain ⟨h1, h2⟩ := log_bounds l (by omega)
  set k := Nat.log 2 l
  have h4 : 4 ≤ 2 ^ k := by
    have hk2 : 2 ≤ k := Nat.le_log_of_pow_le (by norm_num) (by omega)
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk2
  have h1' : 1 ≤ 2 ^ k := by omega
  rw [Nat.cast_sub h1']
  push_cast
  have e1 : ((2 ^ k : ℕ) : ℝ) ≤ l := by exact_mod_cast h1
  have e2 : (l : ℝ) < 2 * 2 ^ k := by exact_mod_cast h2
  have e3 : (4 : ℝ) ≤ 2 ^ k := by exact_mod_cast h4
  push_cast at e1
  constructor <;> linarith

/-- The alphabet size: `|Σ| = 2^{2k(2^k+1)}` with `k = ⌊log λ⌋`. -/
lemma card_alph (F : ℕ → Type) [∀ l, Fintype (F l)]
    (hF : ∀ l, 2 ≤ l → Fintype.card (F l) = 2 ^ (2 * Nat.log 2 l)) (l : ℕ) (hl : 2 ≤ l) :
    (Fintype.card (Alph F l) : ℝ) = (2 : ℝ) ^ ((2 * Nat.log 2 l * (2 ^ Nat.log 2 l + 1) : ℕ) : ℝ) := by
  rw [Real.rpow_natCast]
  unfold Alph mPar
  rw [Fintype.card_fun, Fintype.card_fin, hF l hl]
  push_cast
  rw [← pow_mul]

/-- `|Σ| = 2^{Θ(n log n)}`. -/
lemma alph_bounds (F : ℕ → Type) [∀ l, Fintype (F l)]
    (hF : ∀ l, 2 ≤ l → Fintype.card (F l) = 2 ^ (2 * Nat.log 2 l)) (l : ℕ) (hl : 16 ≤ l) :
    (2 : ℝ) ^ (1 * (nPar F l : ℝ) * Real.logb 2 (nPar F l)) ≤ (Fintype.card (Alph F l) : ℝ) ∧
      (Fintype.card (Alph F l) : ℝ) ≤ (2 : ℝ) ^ (8 * (nPar F l : ℝ) * Real.logb 2 (nPar F l)) := by
  rw [card_alph F hF l (by omega), nPar_eq F hF l (by omega)]
  obtain ⟨h1, h2⟩ := log_bounds l (by omega)
  set k := Nat.log 2 l with hk
  have hk4 : 4 ≤ k := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hP : 16 ≤ 2 ^ k := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk4
  have hP1 : 1 ≤ 2 ^ k := by omega
  rw [Nat.cast_sub hP1]
  push_cast
  set P : ℝ := (2 : ℝ) ^ k with hPdef
  have hPr : (16 : ℝ) ≤ P := by
    rw [hPdef]
    exact_mod_cast hP
  have hkr : (4 : ℝ) ≤ k := by exact_mod_cast hk4
  have hPk : (k : ℝ) ≤ P := by
    rw [hPdef]
    have := Nat.lt_two_pow_self (n := k)
    exact_mod_cast this.le
  have hlog_up : Real.logb 2 (P - 1) ≤ k := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by linarith), Real.rpow_natCast]
    linarith
  have hlog_lo : (k : ℝ) - 1 ≤ Real.logb 2 (P - 1) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
    rw [Real.rpow_sub (by norm_num), Real.rpow_one, Real.rpow_natCast]
    linarith
  constructor
  · apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have h0 : 0 ≤ Real.logb 2 (P - 1) := by linarith
    nlinarith
  · apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    nlinarith


lemma listRec_mono {L : ℕ} {Γ : Type} (C : Finset (Fin L → Γ)) (δ : ℝ) (a b b' : ℕ)
    (h : TFNPRom.IsListRecoverable C δ a b) (hb : b ≤ b') : TFNPRom.IsListRecoverable C δ a b' :=
  fun S hS => (h S hS).trans hb

/-- The logarithmic comparison used for the list size: eventually `2 log λ + log 2 ≤ ε λ^c`. -/
lemma eventually_log_le (c ε : ℝ) (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, 2 * Real.log x + Real.log 2 ≤ ε * x ^ c := by
  have h1 : (fun x : ℝ => Real.log x) =o[atTop] (fun x : ℝ => x ^ c) := isLittleO_log_rpow_atTop hc
  have h2 : (fun _ : ℝ => Real.log 2) =o[atTop] (fun x : ℝ => x ^ c) := by
    apply Asymptotics.isLittleO_const_left.mpr
    right
    exact tendsto_norm_atTop_atTop.comp (tendsto_rpow_atTop hc)
  have hsum : (fun x : ℝ => 2 * Real.log x + Real.log 2) =o[atTop] (fun x : ℝ => x ^ c) :=
    (h1.const_mul_left 2).add h2
  filter_upwards [hsum.bound hε, eventually_gt_atTop 0] with x hx hx0
  have hpos : 0 ≤ x ^ c := Real.rpow_nonneg hx0.le _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hpos] at hx
  exact (le_abs_self _).trans hx

set_option maxHeartbeats 2000000 in
/-- Item 1 of Lemma 5.2 from Theorem 5.3. -/
lemma list_recoverable (F : ℕ → Type) [∀ l, Field (F l)] [∀ l, Fintype (F l)]
    [∀ l, DecidableEq (F l)] (hF : ∀ l, 2 ≤ l → Fintype.card (F l) = 2 ^ (2 * Nat.log 2 l))
    (γ : ∀ l, F l) (hγ : ∀ l, 2 ≤ l → orderOf (γ l) = Fintype.card (F l) - 1)
    (c : ℝ) (hc₀ : 0 < c) (hc₁ : c < 1 / 2) :
    ∀ᶠ l : ℕ in atTop,
      TFNPRom.IsListRecoverable (code F γ l) (1 - 1 / (5 * Real.sqrt (nPar F l)))
        ⌈(2 : ℝ) ^ ((l : ℝ) ^ c)⌉₊ ⌊(2 : ℝ) ^ (20 * (l : ℝ) ^ c * Real.logb 2 l)⌋₊ := by
  have hev := tendsto_natCast_atTop_atTop.eventually (eventually_log_le c (1 / 5) hc₀ (by norm_num))
  filter_upwards [hev, eventually_ge_atTop 48400] with l hlog hl
  have hlr : (48400 : ℝ) ≤ l := by exact_mod_cast hl
  have hlpos : (0 : ℝ) < l := by linarith
  -- notation
  obtain ⟨hP1, hP2⟩ := log_bounds l (by omega)
  set k := Nat.log 2 l with hk
  set P : ℕ := 2 ^ k with hPdef
  have hq : Fintype.card (F l) = P * P := by
    rw [hF l (by omega), hPdef, ← pow_add, two_mul]
  have hP1' : 1 ≤ P := Nat.one_le_two_pow
  have hn : nPar F l = P - 1 := nPar_eq F hF l (by omega)
  have hm : mPar l = P + 1 := rfl
  have hN : Fintype.card (F l) - 1 = (P - 1) * (P + 1) := by
    rw [hq]
    zify [hP1', Nat.one_le_iff_ne_zero.mpr (by positivity : P * P ≠ 0)]
    ring
  have hPr1 : ((P : ℕ) : ℝ) ≤ l := by exact_mod_cast hP1
  have hPr2 : (l : ℝ) < 2 * (P : ℝ) := by exact_mod_cast hP2
  have hPbig : (24200 : ℝ) < (P : ℝ) := by linarith
  set n := nPar F l with hndef
  have hnr : (n : ℝ) = (P : ℝ) - 1 := by rw [hn, Nat.cast_sub hP1']; push_cast; ring
  have hn1 : (1 : ℝ) ≤ n := by linarith
  set Nn := Fintype.card (F l) - 1 with hNndef
  have hNr : (Nn : ℝ) = ((P : ℝ) - 1) * ((P : ℝ) + 1) := by
    rw [hN]
    push_cast [Nat.cast_sub hP1']
    ring
  -- the parameters
  set lc : ℝ := (l : ℝ) ^ c with hlc
  have hlc1 : 1 ≤ lc := Real.one_le_rpow (by linarith) hc₀.le
  have hlc_sqrt : lc ≤ Real.sqrt l := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) hc₁.le
  have hsqrt_big : (220 : ℝ) ≤ Real.sqrt l := by
    rw [show (220 : ℝ) = Real.sqrt (220 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  have hsqrt_sq : Real.sqrt l * Real.sqrt l = l := Real.mul_self_sqrt hlpos.le
  set s : ℕ := ⌊10 * lc⌋₊ with hsdef
  have hs_le : (s : ℝ) ≤ 10 * lc := Nat.floor_le (by positivity)
  have hs_gt : 10 * lc < (s : ℝ) + 1 := Nat.lt_floor_add_one _
  have hs1 : 1 ≤ s := by
    rw [hsdef, Nat.one_le_floor_iff]
    linarith
  have hsr1 : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  set a : ℕ := ⌈(2 : ℝ) ^ lc⌉₊ with hadef
  have ha_le : (a : ℝ) ≤ (2 : ℝ) ^ lc + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have ha_pos : 0 < a := Nat.ceil_pos.mpr (by positivity)
  have har1 : (1 : ℝ) ≤ a := by exact_mod_cast ha_pos
  set d := kPar F l with hddef
  have hd_le : (d : ℝ) ≤ (Nn : ℝ) / (10 * Real.sqrt n) := by
    rw [hddef]
    unfold kPar
    exact Nat.floor_le (by positivity)
  have hsqn : Real.sqrt n ≤ n := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have hsqn1 : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr hn1
  have hd1 : 1 ≤ d := by
    rw [hddef]
    unfold kPar
    rw [Nat.one_le_floor_iff]
    show (1 : ℝ) ≤ (NPar F l : ℝ) / (10 * Real.sqrt (nPar F l))
    have : (NPar F l : ℝ) = (Nn : ℝ) := rfl
    rw [this, ← hndef, le_div_iff₀ (by positivity), hNr]
    have h10 := mul_le_mul_of_nonneg_left (show (10 : ℝ) ≤ (P : ℝ) + 1 by linarith)
      (show (0 : ℝ) ≤ (P : ℝ) - 1 by linarith)
    linarith
  have hdr1 : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  clear_value lc s a d
  -- X = (N a)^{1/(s+1)} ≤ 1.1
  have hNa_pos : 0 < (Nn : ℝ) * a := by
    rw [hNr]
    have : (0 : ℝ) < ((P : ℝ) - 1) * ((P : ℝ) + 1) := mul_pos (by linarith) (by linarith)
    positivity
  have hX : ((Nn : ℝ) * a) ^ ((1 : ℝ) / ((s : ℝ) + 1)) ≤ 11 / 10 := by
    rw [Real.rpow_def_of_pos hNa_pos]
    have hlog11 : 1 - (11 / 10 : ℝ)⁻¹ ≤ Real.log (11 / 10) :=
      Real.one_sub_inv_le_log_of_pos (by norm_num)
    have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    have hlogNa : Real.log ((Nn : ℝ) * a) ≤ 2 * Real.log l + (lc + 1) * Real.log 2 := by
      have hNpos : (0 : ℝ) < Nn := by
        rw [hNr]
        exact mul_pos (by linarith) (by linarith)
      have hN_le : (Nn : ℝ) ≤ (l : ℝ) ^ 2 := by
        have hPP := mul_le_mul hPr1 hPr1 (Nat.cast_nonneg _) hlpos.le
        rw [hNr, sq]
        nlinarith [hPP]
      rw [Real.log_mul hNpos.ne' (by positivity)]
      have e1 : Real.log Nn ≤ 2 * Real.log l := by
        have : Real.log ((l : ℝ) ^ 2) = 2 * Real.log l := by
          rw [Real.log_pow]
          norm_num
        rw [← this]
        exact Real.log_le_log hNpos hN_le
      have e2 : Real.log a ≤ (lc + 1) * Real.log 2 := by
        have h2lc : (1 : ℝ) ≤ (2 : ℝ) ^ lc := Real.one_le_rpow (by norm_num) (by positivity)
        have : (a : ℝ) ≤ (2 : ℝ) ^ (lc + 1) := by
          rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
          linarith
        calc Real.log a ≤ Real.log ((2 : ℝ) ^ (lc + 1)) := Real.log_le_log (by positivity) this
          _ = (lc + 1) * Real.log 2 := by rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hexp : Real.log ((Nn : ℝ) * a) * ((1 : ℝ) / ((s : ℝ) + 1)) ≤ Real.log (11 / 10) := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      have hlogl : 2 * Real.log l + Real.log 2 ≤ 1 / 5 * lc := hlog
      have h11 : (1 / 11 : ℝ) ≤ Real.log (11 / 10) := by
        have := hlog11
        norm_num at this ⊢
        linarith
      have h1 : (1 / 11 : ℝ) * (10 * lc) ≤ Real.log (11 / 10) * ((s : ℝ) + 1) :=
        mul_le_mul h11 hs_gt.le (by positivity) (by linarith)
      have h2 : lc * Real.log 2 ≤ lc * 0.6931471808 :=
        mul_le_mul_of_nonneg_left hlog2.le (by positivity)
      have h3 : (lc + 1) * Real.log 2 = lc * Real.log 2 + Real.log 2 := by ring
      linarith
    calc Real.exp (Real.log ((Nn : ℝ) * a) * ((1 : ℝ) / ((s : ℝ) + 1)))
        ≤ Real.exp (Real.log (11 / 10)) := Real.exp_le_exp.mpr hexp
      _ = 11 / 10 := Real.exp_log (by norm_num)
  -- hypotheses of Theorem 5.3
  have hmdvd : mPar l ∣ Fintype.card (F l) - 1 := by
    rw [hm]
    show P + 1 ∣ Nn
    rw [hN]
    exact Dvd.intro_left _ rfl
  have hl22 : 10 * Real.sqrt l ≤ (l : ℝ) / 22 := by
    have := mul_le_mul_of_nonneg_left hsqrt_big (Real.sqrt_nonneg (l : ℝ))
    nlinarith
  have hs_P : (s : ℝ) ≤ (P : ℝ) / 11 := by
    have : 10 * lc ≤ 10 * Real.sqrt l := by linarith
    linarith
  have hs_m : s ≤ mPar l := by
    rw [hm]
    have : (s : ℝ) ≤ (P : ℝ) + 1 := by linarith
    exact_mod_cast this
  have h5 : (0 : ℝ) < 5 * Real.sqrt n := by positivity
  have hδ0 : 0 < 1 - 1 / (5 * Real.sqrt n) := by
    have : 1 / (5 * Real.sqrt n) < 1 := by
      rw [div_lt_one h5]
      linarith only [hsqn1]
    linarith only [this]
  have hδ1 : 1 - 1 / (5 * Real.sqrt n) < 1 := by
    have : 0 < 1 / (5 * Real.sqrt n) := by positivity
    linarith
  have hY : ((Nn : ℝ) * a * (d : ℝ) ^ s) ^ ((1 : ℝ) / ((s : ℝ) + 1)) ≤ 11 / 10 * d := by
    rw [Real.mul_rpow hNa_pos.le (by positivity)]
    have hds : ((d : ℝ) ^ s) ^ ((1 : ℝ) / ((s : ℝ) + 1)) ≤ d := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      calc (d : ℝ) ^ ((s : ℝ) * (1 / ((s : ℝ) + 1))) ≤ (d : ℝ) ^ (1 : ℝ) := by
            apply Real.rpow_le_rpow_of_exponent_le hdr1
            rw [mul_one_div, div_le_one (by positivity)]
            linarith
        _ = d := Real.rpow_one _
    exact mul_le_mul hX hds (by positivity) (by norm_num)
  have hD : (10 / 11 : ℝ) * ((P : ℝ) + 1) ≤ ((P : ℝ) + 1) - s + 1 := by linarith
  have h1 : (1 + (s : ℝ) / ((10 * s : ℕ) : ℝ)) *
      (((Fintype.card (F l) - 1 : ℕ) : ℝ) * (a : ℝ) * (d : ℝ) ^ s) ^ ((1 : ℝ) / ((s : ℝ) + 1)) /
        (((mPar l : ℕ) : ℝ) - s + 1) ≤
      (1 - (1 - 1 / (5 * Real.sqrt n))) * ((Fintype.card (F l) - 1 : ℕ) : ℝ) / (mPar l : ℕ) := by
    have hs0 : (s : ℝ) ≠ 0 := by positivity
    have e1 : (1 + (s : ℝ) / ((10 * s : ℕ) : ℝ)) = 11 / 10 := by
      push_cast
      field_simp
      ring
    rw [e1, hm]
    push_cast
    have hDpos : 0 < ((P : ℝ) + 1) - s + 1 := by linarith
    have hPpos : (0 : ℝ) < (P : ℝ) + 1 := by linarith
    rw [div_le_div_iff₀ hDpos hPpos]
    have hd2 : (d : ℝ) * (10 * Real.sqrt n) ≤ Nn := by
      rw [le_div_iff₀ (by positivity)] at hd_le
      exact hd_le
    have hsq : 0 < Real.sqrt n := by positivity
    have hrhs : (1 - (1 - 1 / (5 * Real.sqrt n))) * (Nn : ℝ) = (Nn : ℝ) / (5 * Real.sqrt n) := by
      ring
    rw [hrhs]
    have hdN : (2 : ℝ) * d ≤ (Nn : ℝ) / (5 * Real.sqrt n) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    calc 11 / 10 * ((Nn : ℝ) * a * (d : ℝ) ^ s) ^ ((1 : ℝ) / ((s : ℝ) + 1)) * ((P : ℝ) + 1)
        ≤ 11 / 10 * (11 / 10 * d) * ((P : ℝ) + 1) := by
          apply mul_le_mul_of_nonneg_right _ hPpos.le
          linarith
      _ = (1331 / 1000 * d) * ((10 / 11) * ((P : ℝ) + 1)) := by ring
      _ ≤ (2 * d) * (((P : ℝ) + 1) - s + 1) := by
          apply mul_le_mul _ hD (by positivity) (by positivity)
          linarith
      _ ≤ (Nn : ℝ) / (5 * Real.sqrt n) * (((P : ℝ) + 1) - s + 1) :=
          mul_le_mul_of_nonneg_right hdN hDpos.le
  have h2 : (((10 * s : ℕ) : ℝ) + s) *
      (((Fintype.card (F l) - 1 : ℕ) : ℝ) * (a : ℝ) / d) ^ ((1 : ℝ) / ((s : ℝ) + 1)) <
      (Fintype.card (F l) : ℝ) := by
    have hle : ((Nn : ℝ) * a / d) ^ ((1 : ℝ) / ((s : ℝ) + 1)) ≤ 11 / 10 := by
      refine le_trans (Real.rpow_le_rpow (by positivity) ?_ (by positivity)) hX
      exact div_le_self hNa_pos.le hdr1
    have hqr : (Fintype.card (F l) : ℝ) = (P : ℝ) * P := by
      rw [hq]
      push_cast
      ring
    rw [hqr]
    push_cast
    have hl1 : Real.sqrt l ≤ l := by
      have := mul_le_mul_of_nonneg_left hsqrt_big (Real.sqrt_nonneg (l : ℝ))
      nlinarith
    have hPP : (l : ℝ) * l < 4 * ((P : ℝ) * P) := by nlinarith
    calc (10 * (s : ℝ) + s) * ((Nn : ℝ) * a / d) ^ ((1 : ℝ) / ((s : ℝ) + 1))
        ≤ (10 * (s : ℝ) + s) * (11 / 10) := mul_le_mul_of_nonneg_left hle (by positivity)
      _ ≤ 121 * l := by nlinarith
      _ < (P : ℝ) * P := by nlinarith
  have hγl : orderOf (γ l) = Fintype.card (F l) - 1 := hγ l (by omega)
  have hβ : 0 < 10 * s := by omega
  have hres := TFNPRom.fact_2 (γ l) hγl (mPar l) d s a (10 * s) (1 - 1 / (5 * Real.sqrt n)) hmdvd ha_pos hβ hs1 hs_m hδ0 hδ1 h1 h2
  rw [hddef] at hres
  apply listRec_mono _ _ _ _ _ hres
  apply Nat.le_floor
  rw [hq]
  have hk_log : (k : ℝ) ≤ Real.logb 2 l := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hlpos, Real.rpow_natCast]
    exact_mod_cast hP1
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  push_cast
  rw [show ((P : ℝ) * P) ^ s = (2 : ℝ) ^ ((2 * k * s : ℕ) : ℝ) by
    rw [Real.rpow_natCast, hPdef]
    push_cast
    rw [← pow_add, ← pow_mul]
    ring_nf]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  have h1' : (k : ℝ) * s ≤ Real.logb 2 l * (10 * lc) :=
    mul_le_mul hk_log hs_le (Nat.cast_nonneg s) (by linarith)
  nlinarith

end Lemma52Proof

open Lemma52Proof

/-- **Lemma 5.2** (Coladangelo et al., arXiv:2608.31112, p.23). -/
theorem solution (F : ℕ → Type) [∀ l, Field (F l)] [∀ l, Fintype (F l)]
    [∀ l, DecidableEq (F l)] (hF : ∀ l, 2 ≤ l → Fintype.card (F l) = 2 ^ (2 * Nat.log 2 l))
    (γ : ∀ l, F l) (hγ : ∀ l, 2 ≤ l → orderOf (γ l) = Fintype.card (F l) - 1) :
    (∀ l, 0 ∈ code F γ l ∧ (∀ x ∈ code F γ l, ∀ y ∈ code F γ l, x + y ∈ code F γ l) ∧
        ∀ a : F l, ∀ x ∈ code F γ l, a • x ∈ code F γ l) ∧
      (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ l : ℕ in atTop,
        a * (l : ℝ) ≤ (nPar F l : ℝ) ∧ (nPar F l : ℝ) ≤ b * (l : ℝ)) ∧
      (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ l : ℕ in atTop,
        (nPar F l : ℝ) ^ (a * (nPar F l : ℝ)) ≤ (Fintype.card (Alph F l) : ℝ) ∧
          (Fintype.card (Alph F l) : ℝ) ≤ (nPar F l : ℝ) ^ (b * (nPar F l : ℝ))) ∧
      (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ l : ℕ in atTop,
        (2 : ℝ) ^ (a * (nPar F l : ℝ) * Real.logb 2 (nPar F l)) ≤ (Fintype.card (Alph F l) : ℝ) ∧
          (Fintype.card (Alph F l) : ℝ) ≤ (2 : ℝ) ^ (b * (nPar F l : ℝ) * Real.logb 2 (nPar F l))) ∧
      ∀ c : ℝ, 0 < c → c < 1 / 2 → ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ᶠ l : ℕ in atTop,
        TFNPRom.IsListRecoverable (code F γ l) (1 - 1 / (5 * Real.sqrt (nPar F l)))
          ⌈(2 : ℝ) ^ ((l : ℝ) ^ c)⌉₊ ⌊(2 : ℝ) ^ (C₀ * (l : ℝ) ^ c * Real.logb 2 l)⌋₊ := by
  refine ⟨fun l => code_linear F γ l, ⟨1 / 4, 1, by norm_num, by norm_num, ?_⟩,
    ⟨1, 8, by norm_num, by norm_num, ?_⟩, ⟨1, 8, by norm_num, by norm_num, ?_⟩,
    fun c hc₀ hc₁ => ⟨20, by norm_num, list_recoverable F hF γ hγ c hc₀ hc₁⟩⟩
  · filter_upwards [eventually_ge_atTop 4] with l hl
    exact nPar_theta F hF l hl
  · filter_upwards [eventually_ge_atTop 16] with l hl
    have h := alph_bounds F hF l hl
    have hn : (1 : ℝ) ≤ nPar F l := by
      have := (nPar_theta F hF l (by omega)).1
      have h16 : (16 : ℝ) ≤ l := by exact_mod_cast hl
      linarith
    have hconv : ∀ x : ℝ, (nPar F l : ℝ) ^ (x * (nPar F l : ℝ)) =
        (2 : ℝ) ^ (x * (nPar F l : ℝ) * Real.logb 2 (nPar F l)) := by
      intro x
      have hnpos : (0 : ℝ) < nPar F l := by linarith
      rw [Real.rpow_def_of_pos hnpos, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.logb]
      congr 1
      have hl2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      field_simp
    rw [hconv, hconv]
    exact h
  · filter_upwards [eventually_ge_atTop 16] with l hl
    exact alph_bounds F hF l hl
