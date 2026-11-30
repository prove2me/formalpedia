-- Prove2me | solution 1 for BrickworkPorterThomas.Convergence.total_variation_convergence
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:12:11.920143+00:00
-- url     : https://prove2.me/submissions/16757c93-3306-4af6-a98a-1efd90cca53b

import Theorems.hex_2f.hex_f0.Thm_BrickworkPorterThomas_Convergence_tv_bound_design
import Theorems.hex_45.hex_04.Thm_BrickworkPorterThomas_Convergence_brickwork_design_depth
open MeasureTheory
open BrickworkPorterThomas.Convergence
namespace BPTMainAux
lemma sqrt_log_div_le (n : ℕ) (hn : 2 ≤ n) (m c₁ c₂ : ℝ) (hm : 0 ≤ m) (hc₁ : 0 < c₁)
    (k : ℕ) (hk : 2 ≤ k)
    (hlo : c₁ * (n : ℝ) ^ (2 * m) * Real.log n ≤ k)
    (hhi : (k : ℝ) ≤ c₂ * (n : ℝ) ^ (2 * m) * Real.log n) :
    Real.sqrt (Real.log k / k) ≤
      Real.sqrt ((|Real.log c₂| / Real.log 2 + 2 * m + 1) / c₁) * (n : ℝ) ^ (-m) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn2
  have hlognpos : 0 < Real.log n := lt_of_lt_of_le hlog2 hlogn
  have hP : 0 < (n : ℝ) ^ (2 * m) := Real.rpow_pos_of_pos hn0 _
  have hL : 0 < (n : ℝ) ^ (2 * m) * Real.log n := mul_pos hP hlognpos
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hc₂L : 0 < c₂ * ((n : ℝ) ^ (2 * m) * Real.log n) := by
    have := lt_of_lt_of_le hk0 hhi; linarith [mul_assoc c₂ ((n : ℝ) ^ (2 * m)) (Real.log n)]
  have hc₂ : 0 < c₂ := by
    by_contra h; push Not at h
    have : c₂ * ((n : ℝ) ^ (2 * m) * Real.log n) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hL.le
    linarith
  have hlogk : Real.log k ≤ (|Real.log c₂| / Real.log 2 + 2 * m + 1) * Real.log n := by
    have h1 : Real.log k ≤ Real.log (c₂ * ((n : ℝ) ^ (2 * m) * Real.log n)) :=
      Real.log_le_log hk0 (by linarith [mul_assoc c₂ ((n : ℝ) ^ (2 * m)) (Real.log n)])
    rw [Real.log_mul hc₂.ne' hL.ne', Real.log_mul hP.ne' hlognpos.ne',
      Real.log_rpow hn0] at h1
    have h2 : Real.log (Real.log n) ≤ Real.log n := by
      have := Real.log_le_sub_one_of_pos hlognpos; linarith
    have h3 : Real.log c₂ ≤ |Real.log c₂| / Real.log 2 * Real.log n := by
      have h4 : |Real.log c₂| ≤ |Real.log c₂| / Real.log 2 * Real.log n := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
        exact mul_le_mul_of_nonneg_left hlogn (abs_nonneg _)
      exact le_trans (le_abs_self _) h4
    nlinarith
  have hlogk0 : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
  have hB : 0 < |Real.log c₂| / Real.log 2 + 2 * m + 1 := by
    have : 0 ≤ |Real.log c₂| / Real.log 2 := div_nonneg (abs_nonneg _) hlog2.le
    linarith
  have hmain : Real.log k / k ≤ (|Real.log c₂| / Real.log 2 + 2 * m + 1) / c₁ *
      ((n : ℝ) ^ (-m)) ^ 2 := by
    have hsq : ((n : ℝ) ^ (-m)) ^ 2 = ((n : ℝ) ^ (2 * m))⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le, ← Real.rpow_neg hn0.le]
      congr 1; push_cast; ring
    rw [hsq, div_le_iff₀ hk0]
    have hk' : c₁ * ((n : ℝ) ^ (2 * m) * Real.log n) ≤ k := by
      linarith [mul_assoc c₁ ((n : ℝ) ^ (2 * m)) (Real.log n)]
    calc Real.log k ≤ (|Real.log c₂| / Real.log 2 + 2 * m + 1) * Real.log n := hlogk
      _ = (|Real.log c₂| / Real.log 2 + 2 * m + 1) / c₁ * ((n : ℝ) ^ (2 * m))⁻¹ *
            (c₁ * ((n : ℝ) ^ (2 * m) * Real.log n)) := by
          field_simp
      _ ≤ (|Real.log c₂| / Real.log 2 + 2 * m + 1) / c₁ * ((n : ℝ) ^ (2 * m))⁻¹ * k := by
          apply mul_le_mul_of_nonneg_left hk'
          exact mul_nonneg (div_nonneg hB.le hc₁.le) (inv_nonneg.mpr hP.le)
  have hnm : 0 ≤ (n : ℝ) ^ (-m) := (Real.rpow_pos_of_pos hn0 _).le
  calc Real.sqrt (Real.log k / k)
      ≤ Real.sqrt ((|Real.log c₂| / Real.log 2 + 2 * m + 1) / c₁ * ((n : ℝ) ^ (-m)) ^ 2) :=
        Real.sqrt_le_sqrt hmain
    _ = Real.sqrt ((|Real.log c₂| / Real.log 2 + 2 * m + 1) / c₁) * (n : ℝ) ^ (-m) := by
        rw [Real.sqrt_mul (div_nonneg hB.le hc₁.le), Real.sqrt_sq hnm]
end BPTMainAux
open BPTMainAux in
theorem solution :
    (∃ C : ℝ, 0 < C ∧ ∀ (M l k : ℕ) (b : Bits (2 * M)), 1 ≤ M → 2 ≤ k →
        IsApproxDesign (circuitLaw M l) k (designTol M k) →
        FoundationsRL.DECLower.tvDist (outputLaw M l b) (haarOutputLaw (2 * M) b) ≤
          C * Real.sqrt (Real.log k / k)) ∧
    (∀ m : ℝ, 0 ≤ m → ∀ c₁ c₂ : ℝ, 0 < c₁ → ∃ C : ℝ, 0 < C ∧
        ∀ (M l k : ℕ) (b : Bits (2 * M)), 1 ≤ M → 2 ≤ k →
        c₁ * ((2 * M : ℕ) : ℝ) ^ (2 * m) * Real.log (2 * M : ℕ) ≤ k →
        (k : ℝ) ≤ c₂ * ((2 * M : ℕ) : ℝ) ^ (2 * m) * Real.log (2 * M : ℕ) →
        IsApproxDesign (circuitLaw M l) k (designTol M k) →
        FoundationsRL.DECLower.tvDist (outputLaw M l b) (haarOutputLaw (2 * M) b) ≤
          C * ((2 * M : ℕ) : ℝ) ^ (-m)) ∧
    (∀ m : ℝ, 0 ≤ m → ∃ (kSeq lSeq : ℕ → ℕ) (a₁ a₂ e₁ e₂ C : ℝ),
        0 < a₁ ∧ 0 < a₂ ∧ 0 < e₁ ∧ 0 < e₂ ∧ 0 < C ∧
        ∀ M : ℕ, 1 ≤ M →
          2 ≤ kSeq (2 * M) ∧
          a₁ * ((2 * M : ℕ) : ℝ) ^ (2 * m) * Real.log (2 * M : ℕ) ≤ kSeq (2 * M) ∧
          (kSeq (2 * M) : ℝ) ≤ a₂ * ((2 * M : ℕ) : ℝ) ^ (2 * m) * Real.log (2 * M : ℕ) ∧
          e₁ * ((2 * M : ℕ) : ℝ) ^ (2 * m + 1) * Real.log (2 * M : ℕ) ≤ lSeq (2 * M) ∧
          (lSeq (2 * M) : ℝ) ≤ e₂ * ((2 * M : ℕ) : ℝ) ^ (2 * m + 1) * Real.log (2 * M : ℕ) ∧
          IsApproxDesign (circuitLaw M (lSeq (2 * M))) (kSeq (2 * M)) (designTol M (kSeq (2 * M))) ∧
          ∀ b : Bits (2 * M),
            FoundationsRL.DECLower.tvDist (outputLaw M (lSeq (2 * M)) b)
                (haarOutputLaw (2 * M) b) ≤ C * ((2 * M : ℕ) : ℝ) ^ (-m)) := by
  obtain ⟨C₁, hC₁, hTV⟩ := tv_bound_design
  obtain ⟨CD, hCD, hDD⟩ := brickwork_design_depth
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2' : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have hlog2'' : 0.69 < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  refine ⟨⟨C₁, hC₁, hTV⟩, ?_, ?_⟩
  · intro m hm c₁ c₂ hc₁
    set B := |Real.log c₂| / Real.log 2 + 2 * m + 1 with hBdef
    have hB : 0 < B := by
      have : 0 ≤ |Real.log c₂| / Real.log 2 := div_nonneg (abs_nonneg _) hlog2.le
      linarith
    refine ⟨C₁ * Real.sqrt (B / c₁), mul_pos hC₁ (Real.sqrt_pos.mpr (div_pos hB hc₁)), ?_⟩
    intro M l k b hM hk hlo hhi hdes
    have h1 := hTV M l k b hM hk hdes
    have h2 := sqrt_log_div_le (2 * M) (by omega) m c₁ c₂ hm hc₁ k hk hlo hhi
    calc _ ≤ C₁ * Real.sqrt (Real.log k / k) := h1
      _ ≤ C₁ * (Real.sqrt (B / c₁) * ((2 * M : ℕ) : ℝ) ^ (-m)) :=
          mul_le_mul_of_nonneg_left h2 hC₁.le
      _ = _ := by ring
  · intro m hm
    let L : ℕ → ℝ := fun n => (n : ℝ) ^ (2 * m) * Real.log n
    let kSeq : ℕ → ℕ := fun n => ⌈3 * L n⌉₊
    let lSeq : ℕ → ℕ := fun n => ⌈CD * (1 + Real.log 2) * n * kSeq n⌉₊
    set B := |Real.log 5| / Real.log 2 + 2 * m + 1 with hBdef
    have hB : 0 < B := by
      have : 0 ≤ |Real.log 5| / Real.log 2 := div_nonneg (abs_nonneg _) hlog2.le
      linarith
    refine ⟨kSeq, lSeq, 3, 5, 3 * (CD * (1 + Real.log 2)), 5 * (CD * (1 + Real.log 2)) + 1,
      C₁ * Real.sqrt (B / 3), by norm_num, by norm_num, by positivity, by positivity,
      mul_pos hC₁ (Real.sqrt_pos.mpr (div_pos hB (by norm_num))), ?_⟩
    intro M hM
    set n := 2 * M with hn
    have hn2 : 2 ≤ n := by omega
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hn2r : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have hlogn : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn2r
    have hP1 : 1 ≤ (n : ℝ) ^ (2 * m) := Real.one_le_rpow (by linarith) (by linarith)
    have hLge : Real.log 2 ≤ L n := by
      show Real.log 2 ≤ (n : ℝ) ^ (2 * m) * Real.log n
      nlinarith
    have hLpos : 0 < L n := lt_of_lt_of_le hlog2 hLge
    have hk_lo : 3 * L n ≤ kSeq n := Nat.le_ceil _
    have hk_hi : (kSeq n : ℝ) ≤ 5 * L n := by
      have := Nat.ceil_lt_add_one (show 0 ≤ 3 * L n by positivity)
      have h1 : 1 ≤ 2 * L n := by linarith
      show (⌈3 * L n⌉₊ : ℝ) ≤ 5 * L n
      linarith
    have hk2 : 2 ≤ kSeq n := by
      have : (2 : ℝ) < kSeq n := by linarith
      exact_mod_cast this.le
    have hkpos : (0 : ℝ) < kSeq n := by exact_mod_cast (by omega : 0 < kSeq n)
    have hnL : (n : ℝ) * L n = (n : ℝ) ^ (2 * m + 1) * Real.log n := by
      show (n : ℝ) * ((n : ℝ) ^ (2 * m) * Real.log n) = (n : ℝ) ^ (2 * m + 1) * Real.log n
      rw [Real.rpow_add hn0, Real.rpow_one]; ring
    have hl_lo : CD * (1 + Real.log 2) * n * kSeq n ≤ lSeq n := Nat.le_ceil _
    have hl_hi : (lSeq n : ℝ) ≤ CD * (1 + Real.log 2) * n * kSeq n + 1 := by
      have := Nat.ceil_lt_add_one (show 0 ≤ CD * (1 + Real.log 2) * n * kSeq n by positivity)
      exact this.le
    have hnL1 : 1 ≤ (n : ℝ) ^ (2 * m + 1) * Real.log n := by
      rw [← hnL]; nlinarith
    have hk_lo' : 3 * (n : ℝ) ^ (2 * m) * Real.log n ≤ kSeq n := by
      have := hk_lo; simp only [L] at this; linarith
    have hk_hi' : (kSeq n : ℝ) ≤ 5 * (n : ℝ) ^ (2 * m) * Real.log n := by
      have := hk_hi; simp only [L] at this; linarith
    refine ⟨hk2, hk_lo', hk_hi', ?_, ?_, ?_, ?_⟩
    · 
      calc 3 * (CD * (1 + Real.log 2)) * (n : ℝ) ^ (2 * m + 1) * Real.log n
          = CD * (1 + Real.log 2) * n * (3 * L n) := by
            rw [mul_assoc (3 * (CD * (1 + Real.log 2))), ← hnL]; ring
        _ ≤ CD * (1 + Real.log 2) * n * kSeq n := by
            apply mul_le_mul_of_nonneg_left hk_lo; positivity
        _ ≤ lSeq n := hl_lo
    · calc (lSeq n : ℝ) ≤ CD * (1 + Real.log 2) * n * kSeq n + 1 := hl_hi
        _ ≤ CD * (1 + Real.log 2) * n * (5 * L n) + 1 := by
            have : 0 ≤ CD * (1 + Real.log 2) * n := by positivity
            nlinarith
        _ ≤ (5 * (CD * (1 + Real.log 2)) + 1) * (n : ℝ) ^ (2 * m + 1) * Real.log n := by
            have : CD * (1 + Real.log 2) * n * (5 * L n) =
                5 * (CD * (1 + Real.log 2)) * ((n : ℝ) ^ (2 * m + 1) * Real.log n) := by
              rw [← hnL]; ring
            rw [this]; nlinarith
    · 
      have hε0 : 0 < designTol M (kSeq n) := by unfold designTol; positivity
      have hε1 : designTol M (kSeq n) < 1 := by
        unfold designTol
        have h2 : (1 : ℝ) < (2 : ℝ) ^ (2 * M) := one_lt_pow₀ (by norm_num) (by omega)
        have h3 : ((2 : ℝ) ^ (2 * M))⁻¹ < 1 := inv_lt_one_of_one_lt₀ h2
        exact pow_lt_one₀ (by positivity) h3 (by omega)
      apply hDD M (kSeq n) (lSeq n) _ hM (by omega) hε0 hε1
      have hlogε : Real.log (1 / designTol M (kSeq n)) = (kSeq n : ℝ) * n * Real.log 2 := by
        unfold designTol
        rw [one_div, ← inv_pow, inv_inv, Real.log_pow, Real.log_pow]
        push_cast [hn]; ring
      rw [hlogε]
      calc CD * (((2 * M : ℕ) : ℝ) * kSeq n + kSeq n * n * Real.log 2)
          = CD * (1 + Real.log 2) * n * kSeq n := by rw [← hn]; ring
        _ ≤ lSeq n := hl_lo
    · intro b
      have hdes : IsApproxDesign (circuitLaw M (lSeq n)) (kSeq n) (designTol M (kSeq n)) := by
        have hε0 : 0 < designTol M (kSeq n) := by unfold designTol; positivity
        have hε1 : designTol M (kSeq n) < 1 := by
          unfold designTol
          have h2 : (1 : ℝ) < (2 : ℝ) ^ (2 * M) := one_lt_pow₀ (by norm_num) (by omega)
          have h3 : ((2 : ℝ) ^ (2 * M))⁻¹ < 1 := inv_lt_one_of_one_lt₀ h2
          exact pow_lt_one₀ (by positivity) h3 (by omega)
        apply hDD M (kSeq n) (lSeq n) _ hM (by omega) hε0 hε1
        have hlogε : Real.log (1 / designTol M (kSeq n)) = (kSeq n : ℝ) * n * Real.log 2 := by
          unfold designTol
          rw [one_div, ← inv_pow, inv_inv, Real.log_pow, Real.log_pow]
          push_cast [hn]; ring
        rw [hlogε]
        calc CD * (((2 * M : ℕ) : ℝ) * kSeq n + kSeq n * n * Real.log 2)
            = CD * (1 + Real.log 2) * n * kSeq n := by rw [← hn]; ring
          _ ≤ lSeq n := hl_lo
      have h1 := hTV M (lSeq n) (kSeq n) b hM hk2 hdes
      have h5 : |Real.log 5| = Real.log 5 := abs_of_pos (Real.log_pos (by norm_num))
      have h2 := sqrt_log_div_le n hn2 m 3 5 hm (by norm_num) (kSeq n) hk2
        (by simpa [L, mul_assoc] using hk_lo) (by simpa [L, mul_assoc] using hk_hi)
      calc _ ≤ C₁ * Real.sqrt (Real.log (kSeq n) / (kSeq n)) := h1
        _ ≤ C₁ * (Real.sqrt (B / 3) * (n : ℝ) ^ (-m)) :=
            mul_le_mul_of_nonneg_left h2 hC₁.le
        _ = _ := by ring
