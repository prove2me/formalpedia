-- Prove2me | solution 1 for NonadaptiveSFT.lemma_23
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:20:07.074154+00:00
-- url     : https://prove2.me/submissions/2f616f0d-a583-48eb-aad8-26a38f79e264

import Mathlib
import Definitions.hex_ea.hex_15.Def_NonadaptiveSFT_Recovery

section
namespace NonadaptiveSFT.Dev.L23

lemma clog_le_logb (n : ℕ) (hn : 1 ≤ n) : (Nat.clog 2 n : ℝ) ≤ Real.logb 2 n + 1 := by
  rcases Nat.lt_or_ge 1 n with h | h
  · have h1 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) h
    have hc := Nat.clog_pos (b := 2) (by norm_num) h
    have h2 : ((2:ℝ) ^ (Nat.clog 2 n - 1)) < n := by exact_mod_cast h1
    have h3 : Real.logb 2 ((2:ℝ) ^ (Nat.clog 2 n - 1)) < Real.logb 2 n :=
      Real.logb_lt_logb (by norm_num) (by positivity) h2
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h3
    have : ((Nat.clog 2 n - 1 : ℕ) : ℝ) = (Nat.clog 2 n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    simp only [mul_one] at h3
    linarith
  · have : n = 1 := by omega
    subst this; simp

lemma logb_le_nat (L : ℕ) : Real.logb 2 (L : ℝ) ≤ L := by
  rcases Nat.eq_zero_or_pos L with h | h
  · subst h; simp
  · have : (L : ℝ) < 2 ^ L := by exact_mod_cast Nat.lt_two_pow_self
    have := Real.logb_lt_logb (b := 2) (by norm_num) (by exact_mod_cast h) this
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at this
    simpa using this.le

lemma logb_mul_le (m : ℝ) (k : ℕ) (hm : 1 ≤ m) (hmk : m ≤ 2 ^ k) (x : ℝ) (hx : 0 < x) :
    Real.logb 2 (m * x) ≤ k + Real.logb 2 x := by
  rw [Real.logb_mul (by linarith) hx.ne']
  have : Real.logb 2 m ≤ Real.logb 2 ((2:ℝ) ^ k) := Real.logb_le_logb_of_le (by norm_num) (by linarith) hmk
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at this
  simp at this; linarith


/-- `log₂ s ≥ 1` for `s ≥ 2`. -/
lemma one_le_logb (s : ℕ) (hs : 2 ≤ s) : 1 ≤ Real.logb 2 (s : ℝ) := by
  have : Real.logb 2 (2:ℝ) ≤ Real.logb 2 (s : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hs)
  rwa [Real.logb_self_eq_one (by norm_num)] at this

lemma clog_bound (m s : ℕ) (k : ℕ) (hm : 1 ≤ m) (hmk : (m : ℝ) ≤ 2 ^ k) (hs : 2 ≤ s) :
    (Nat.clog 2 (m * s) : ℝ) ≤ (k + 1 + 1) * Real.logb 2 s := by
  have h1 := clog_le_logb (m * s) (by nlinarith)
  have hs0 : (0:ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have h2 := logb_mul_le (m:ℝ) k (by exact_mod_cast hm) hmk (s:ℝ) hs0
  have h3 := one_le_logb s hs
  push_cast at h1
  nlinarith

lemma nls_bound (s : ℕ) (hs : 2 ≤ s) :
    (nls s : ℝ) ≤ 170 * 13 * s * Real.logb 2 s := by
  unfold nls
  have h := clog_bound 2040 s 11 (by norm_num) (by norm_num) hs
  have hs0 : (0:ℝ) ≤ s := by positivity
  push_cast
  calc (170 : ℝ) * s * (Nat.clog 2 (2040 * s) : ℝ) ≤ 170 * s * ((11 + 1 + 1) * Real.logb 2 s) := by
        gcongr
        exact_mod_cast h
    _ = _ := by ring

lemma rcvc_bound (s : ℕ) (hs : 2 ≤ s) :
    ((rc s * vc s : ℕ) : ℝ) ≤ (2 * 20 + 1) * (16384 * 64 + 1) * s * Real.logb 2 s := by
  have h := clog_bound 510 s 9 (by norm_num) (by norm_num) hs
  have hl := one_le_logb s hs
  have hs0 : (2:ℝ) ≤ s := by exact_mod_cast hs
  have hb : bls ^ 2 = 255 / 4 := by
    unfold bls; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hrc : (rc s : ℝ) ≤ 41 * Real.logb 2 s := by
    unfold rc; push_cast
    have : (Nat.clog 2 (510 * s) : ℝ) ≤ (9+1+1) * Real.logb 2 s := by exact_mod_cast h
    nlinarith
  have hvc : (vc s : ℝ) ≤ (16384 * 64 + 1) * s := by
    unfold vc
    have := Nat.ceil_lt_add_one (a := 16384 * bls ^ 2 * (s:ℝ)) (by positivity)
    rw [hb] at this ⊢
    nlinarith
  push_cast
  calc (rc s : ℝ) * vc s ≤ (41 * Real.logb 2 s) * ((16384 * 64 + 1) * s) := by
        apply mul_le_mul hrc hvc (by positivity) (by positivity)
    _ = _ := by ring


lemma qnode_bound (s L : ℕ) (hs : 2 ≤ s) :
    (15 * 2 ^ 30 * L *
      ∑ i ∈ Finset.range (Nat.clog 2 (Kbud s) + 1), 2 ^ i * ⌈(2 * 128 * (Kbud s : ℝ)) / (2 : ℝ) ^ i⌉₊ : ℝ)
      ≤ (15 * 2 ^ 30 * 258 * 31000 * 20) * s * L * Real.logb 2 s := by
  have hK : (Kbud s : ℝ) = 31000 * s := by unfold Kbud; push_cast; ring
  have hK2 : 2 ≤ Kbud s := by unfold Kbud; omega
  have hc := clog_bound 31000 s 15 (by norm_num) (by norm_num) hs
  have hl := one_le_logb s hs
  have hs0 : (2:ℝ) ≤ s := by exact_mod_cast hs
  have hpow : (2:ℝ) ^ Nat.clog 2 (Kbud s) < 2 * (Kbud s : ℝ) := by
    have h1 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (by omega : 1 < Kbud s)
    have hc := Nat.clog_pos (b := 2) (by norm_num) (by omega : 1 < Kbud s)
    have : (2:ℝ) ^ (Nat.clog 2 (Kbud s) - 1) < Kbud s := by exact_mod_cast h1
    have e : (2:ℝ) ^ Nat.clog 2 (Kbud s) = 2 * 2 ^ (Nat.clog 2 (Kbud s) - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [e]; linarith
  have hsum : (∑ i ∈ Finset.range (Nat.clog 2 (Kbud s) + 1),
      ((2:ℝ) ^ i * ⌈(2 * 128 * (Kbud s : ℝ)) / (2 : ℝ) ^ i⌉₊)) ≤
      (Nat.clog 2 (Kbud s) + 1) * (258 * (Kbud s : ℝ)) := by
    calc _ ≤ ∑ i ∈ Finset.range (Nat.clog 2 (Kbud s) + 1), (258 * (Kbud s : ℝ)) := by
          apply Finset.sum_le_sum
          intro i hi
          have hi' : i ≤ Nat.clog 2 (Kbud s) := by simpa [Nat.lt_succ_iff] using hi
          have h2i : (2:ℝ) ^ i ≤ 2 ^ Nat.clog 2 (Kbud s) := pow_le_pow_right₀ (by norm_num) hi'
          have hp : (0:ℝ) < 2 ^ i := by positivity
          have := Nat.ceil_lt_add_one (a := (2 * 128 * (Kbud s : ℝ)) / (2 : ℝ) ^ i) (by positivity)
          have h3 : (2:ℝ) ^ i * ⌈(2 * 128 * (Kbud s : ℝ)) / (2 : ℝ) ^ i⌉₊ ≤
              2 ^ i * ((2 * 128 * (Kbud s : ℝ)) / (2 : ℝ) ^ i + 1) :=
            mul_le_mul_of_nonneg_left this.le hp.le
          have h4 : (2:ℝ) ^ i * ((2 * 128 * (Kbud s : ℝ)) / (2 : ℝ) ^ i + 1) = 2 * 128 * Kbud s + 2 ^ i := by
            field_simp
          linarith
      _ = _ := by simp
  have hcl : ((Nat.clog 2 (Kbud s) : ℕ) : ℝ) + 1 ≤ 20 * Real.logb 2 s := by
    have : Kbud s = 31000 * s := rfl
    rw [this]
    have : (Nat.clog 2 (31000 * s) : ℝ) ≤ (15 + 1 + 1) * Real.logb 2 s := by exact_mod_cast hc
    nlinarith
  have : (∑ i ∈ Finset.range (Nat.clog 2 (Kbud s) + 1),
      ((2:ℝ) ^ i * ⌈(2 * 128 * (Kbud s : ℝ)) / (2 : ℝ) ^ i⌉₊)) ≤ 258 * 31000 * 20 * s * Real.logb 2 s := by
    calc _ ≤ _ := hsum
      _ ≤ (20 * Real.logb 2 s) * (258 * (31000 * s)) := by
        rw [hK]; gcongr
      _ = _ := by ring
  push_cast
  calc (15 * 2 ^ 30 * (L:ℝ)) * _ ≤ (15 * 2 ^ 30 * (L:ℝ)) * (258 * 31000 * 20 * s * Real.logb 2 s) := by
        gcongr
    _ = _ := by ring


lemma qv_bound (s L : ℕ) (hs : 2 ≤ s) (hL : 1 ≤ L) :
    (qv (Kbud s : ℝ) (L : ℝ) (1 / (30 * (Kbud s : ℝ))) : ℝ) ≤ 1081 * L * Real.logb 2 s := by
  have hK : (Kbud s : ℝ) = 31000 * s := by unfold Kbud; push_cast; ring
  have hl := one_le_logb s hs
  have hs0 : (2:ℝ) ≤ s := by exact_mod_cast hs
  have hL1 : (1:ℝ) ≤ L := by exact_mod_cast hL
  set K : ℝ := (Kbud s : ℝ) with hKdef
  have hK1 : 1 ≤ K := by rw [hK]; nlinarith
  have hKs : K ≤ 2 ^ 15 * s := by rw [hK]; nlinarith
  have hγ : 1 / (30 * K) = (1 / (30 * K)) := rfl
  set γ : ℝ := 1 / (30 * K) with hγdef
  have hγ0 : 0 < γ := by positivity
  have hγinv : 1 / γ = 30 * K := by rw [hγdef]; field_simp
  have h3 : 3 * K * L / γ = 90 * K ^ 2 * L := by
    rw [div_eq_mul_inv, ← one_div, hγinv]; ring
  have hphi : phiMax K L γ ≤ 90 * K ^ 2 * L := by
    unfold phiMax
    rw [h3]
    have hb : (1:ℝ) ≤ 90 * K ^ 2 * L := by nlinarith
    calc (90 * K ^ 2 * L) ^ (1 / 4 : ℝ) ≤ (90 * K ^ 2 * L) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hb (by norm_num)
      _ = _ := by simp
  have hphi0 : 0 ≤ phiMax K L γ := by unfold phiMax; positivity
  have hD : Dcut K L γ ≤ 42 * 2 ^ 28 * 30 * 90 * (K ^ 4 * L ^ 2) := by
    unfold Dcut
    have e : 42 * K * L / ((2 : ℝ) ^ (-28 : ℤ) * γ) = 42 * 2 ^ 28 * 30 * (K ^ 2 * L) := by
      have : (2 : ℝ) ^ (-28 : ℤ) = 1 / 2 ^ 28 := by norm_num
      rw [this, div_eq_mul_inv, mul_inv, ← one_div γ, hγinv]
      field_simp
    rw [e]
    calc 42 * 2 ^ 28 * 30 * (K ^ 2 * L) * phiMax K L γ
        ≤ 42 * 2 ^ 28 * 30 * (K ^ 2 * L) * (90 * K ^ 2 * L) := by gcongr
      _ = _ := by ring
  have hD0 : 0 ≤ Dcut K L γ := by
    unfold Dcut
    have : (0:ℝ) ≤ 42 * K * L / ((2 : ℝ) ^ (-28 : ℤ) * γ) := by positivity
    positivity
  have hx : 3 * Dcut K L γ / γ ≤ 2 ^ 127 * ((s:ℝ) ^ 5 * L ^ 2) := by
    rw [div_eq_mul_inv, ← one_div γ, hγinv]
    have h1 : 3 * Dcut K L γ * (30 * K) ≤ 3 * (42 * 2 ^ 28 * 30 * 90 * (K ^ 4 * L ^ 2)) * (30 * K) := by gcongr
    have h2 : K ^ 5 ≤ (2 ^ 15 * (s:ℝ)) ^ 5 := by gcongr
    calc _ ≤ _ := h1
      _ = (3 * 42 * 2 ^ 28 * 30 * 90 * 30) * (K ^ 5 * L ^ 2) := by ring
      _ ≤ (3 * 42 * 2 ^ 28 * 30 * 90 * 30) * ((2 ^ 15 * (s:ℝ)) ^ 5 * L ^ 2) := by gcongr
      _ ≤ _ := by
        have : (3 * 42 * 2 ^ 28 * 30 * 90 * 30 : ℝ) * (2 ^ 15) ^ 5 ≤ 2 ^ 127 := by norm_num
        calc _ = ((3 * 42 * 2 ^ 28 * 30 * 90 * 30 : ℝ) * (2 ^ 15) ^ 5) * ((s:ℝ) ^ 5 * L ^ 2) := by ring
          _ ≤ _ := by gcongr
  have hxpos : 0 < 3 * Dcut K L γ / γ ∨ 3 * Dcut K L γ / γ = 0 := by
    rcases (by positivity : (0:ℝ) ≤ 3 * Dcut K L γ / γ).lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr h.symm
  have hlog : Real.logb 2 (3 * Dcut K L γ / γ) ≤ 127 + 5 * Real.logb 2 s + 2 * L := by
    rcases hxpos with hp | hz
    · calc Real.logb 2 (3 * Dcut K L γ / γ) ≤ Real.logb 2 (2 ^ 127 * ((s:ℝ) ^ 5 * L ^ 2)) :=
            Real.logb_le_logb_of_le (by norm_num) hp hx
        _ = 127 + 5 * Real.logb 2 s + 2 * Real.logb 2 L := by
            rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
              Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
              Real.logb_self_eq_one (by norm_num)]
            push_cast; ring
        _ ≤ _ := by
            have := logb_le_nat L
            linarith
    · rw [hz]; simp; nlinarith
  unfold qv
  have hce : ⌈Real.logb 2 (3 * Dcut K L γ / γ)⌉₊ ≤ ⌈(127 + 5 * Real.logb 2 s + 2 * L : ℝ)⌉₊ :=
    Nat.ceil_mono hlog
  have hcl := Nat.ceil_lt_add_one (a := (127 + 5 * Real.logb 2 s + 2 * L : ℝ)) (by positivity)
  have : (⌈Real.logb 2 (3 * Dcut K L γ / γ)⌉₊ : ℝ) ≤ 128 + 5 * Real.logb 2 s + 2 * L := by
    have : (⌈Real.logb 2 (3 * Dcut K L γ / γ)⌉₊ : ℝ) ≤ ⌈(127 + 5 * Real.logb 2 s + 2 * L : ℝ)⌉₊ := by
      exact_mod_cast hce
    linarith
  push_cast
  nlinarith [mul_pos (by linarith : (0:ℝ) < L) (by linarith : (0:ℝ) < Real.logb 2 s)]

theorem lemma_23 :
    ∃ C : ℝ, 0 < C ∧ ∀ (a d s : ℕ), 1 ≤ a → 1 ≤ d → 2 ≤ s → s < 2 ^ (a * d) →
      (Qtotal s a d : ℝ) ≤ C * s * ((a * d : ℕ) : ℝ) * Real.logb 2 s := by
  refine ⟨170 * 13 + 15 * 2 ^ 30 * 258 * 31000 * 20 + 2048 * 31000 * 1081 +
    (2 * 20 + 1) * (16384 * 64 + 1), by positivity, ?_⟩
  intro a d s ha hd hs _
  have hL : 1 ≤ a * d := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hl := one_le_logb s hs
  have hL1 : (1:ℝ) ≤ ((a * d : ℕ) : ℝ) := by exact_mod_cast hL
  have h1 := nls_bound s hs
  have h2 := qnode_bound s (a * d) hs
  have h3 := qv_bound s (a * d) hs hL
  have h4 := rcvc_bound s hs
  have hs0 : (0:ℝ) ≤ s := by positivity
  unfold Qtotal
  simp only []
  push_cast
  have hK : (Kbud s : ℝ) = 31000 * s := by unfold Kbud; push_cast; ring
  rw [hK] at h3 ⊢
  have h5 : 2048 * (31000 * (s:ℝ)) * (qv (31000 * (s:ℝ)) ((a * d : ℕ) : ℝ) (1 / (30 * (31000 * (s:ℝ))))) ≤
      2048 * 31000 * 1081 * s * ((a * d : ℕ) : ℝ) * Real.logb 2 s := by
    calc _ ≤ 2048 * (31000 * (s:ℝ)) * (1081 * ((a * d : ℕ) : ℝ) * Real.logb 2 s) := by gcongr
      _ = _ := by ring
  have hLs : (1:ℝ) * s * 1 * 1 ≤ s * ((a * d : ℕ) : ℝ) * Real.logb 2 s := by
    have : (0:ℝ) ≤ s := hs0
    nlinarith [mul_le_mul hL1 hl (by norm_num) (by linarith)]
  have h1' : (nls s : ℝ) ≤ 170 * 13 * s * ((a * d : ℕ) : ℝ) * Real.logb 2 s := by
    calc (nls s : ℝ) ≤ 170 * 13 * s * Real.logb 2 s := h1
      _ ≤ _ := by
        have : (170 * 13 * (s:ℝ) * Real.logb 2 s) * 1 ≤ 170 * 13 * s * Real.logb 2 s * ((a * d : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hL1 (by positivity)
        linarith
  have h4' : ((rc s : ℝ) * vc s) ≤ (2 * 20 + 1) * (16384 * 64 + 1) * s * ((a * d : ℕ) : ℝ) * Real.logb 2 s := by
    have h4'' : ((rc s : ℝ) * vc s) ≤ (2 * 20 + 1) * (16384 * 64 + 1) * s * Real.logb 2 s := by
      exact_mod_cast h4
    calc _ ≤ _ := h4''
      _ ≤ _ := by
        have : ((2 * 20 + 1) * (16384 * 64 + 1) * (s:ℝ) * Real.logb 2 s) * 1 ≤
            (2 * 20 + 1) * (16384 * 64 + 1) * s * Real.logb 2 s * ((a * d : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hL1 (by positivity)
        linarith
  have h2' : (15 * 2 ^ 30 * ((a * d : ℕ) : ℝ) * ∑ i ∈ Finset.range (Nat.clog 2 (Kbud s) + 1),
      (2:ℝ) ^ i * ⌈(2 * 128 * (31000 * (s:ℝ))) / (2 : ℝ) ^ i⌉₊) ≤
      (15 * 2 ^ 30 * 258 * 31000 * 20) * s * ((a * d : ℕ) : ℝ) * Real.logb 2 s := by
    rw [← hK]; exact_mod_cast h2
  push_cast at h1' h2' h5 h4'
  linarith [h1', h2', h5, h4']

end NonadaptiveSFT.Dev.L23

namespace NonadaptiveSFT
theorem chk_lemma_23 :
    ∃ C : ℝ, 0 < C ∧ ∀ (a d s : ℕ), 1 ≤ a → 1 ≤ d → 2 ≤ s → s < 2 ^ (a * d) →
      (Qtotal s a d : ℝ) ≤ C * s * ((a * d : ℕ) : ℝ) * Real.logb 2 s :=
  Dev.L23.lemma_23
end NonadaptiveSFT
end

theorem solution : type_of% @NonadaptiveSFT.chk_lemma_23 := @NonadaptiveSFT.chk_lemma_23
