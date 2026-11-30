-- Prove2me | solution 1 for LefebvreVariations.vc_gamma_estimate_le_twenty
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T21:30:11.796373+00:00
-- url     : https://prove2.me/submissions/2c417904-a505-4d26-a641-78a4038aea6d

import Mathlib

def vcFc (n k : ℕ) : ℕ := n.descFactorial k / k.factorial

theorem vcFc_eq (n k : ℕ) : vcFc n k = n.choose k :=
  (Nat.choose_eq_descFactorial_div_factorial n k).symm

def vcT (l m d : ℕ) : ℕ :=
  ∑ k ∈ (Finset.range (l + 1)).filter (fun k => d + m ≤ 2 * k ∨ d + 2 * k ≤ m),
    vcFc m k * vcFc (2 * l - m) (l - k)

def vcAll : Bool := (List.range 21).all fun l => (List.range 41).all fun m =>
  (List.range 41).all fun d =>
    !(decide (1 ≤ l) && decide (m ≤ 2 * l) && decide (d ≤ 2 * l)) ||
      decide (vcT l m d * (24 * l) ^ 12 ≤ 2 * vcFc (2 * l) l * (24 * l - d * d) ^ 12)

theorem vcAll_eq : vcAll = true := by decide +kernel

theorem vc_nat (l m d : ℕ) (hl : 1 ≤ l) (hl20 : l ≤ 20) (hm : m ≤ 2 * l) (hd : d ≤ 2 * l) :
    vcT l m d * (24 * l) ^ 12 ≤ 2 * (2 * l).choose l * (24 * l - d * d) ^ 12 := by
  have h := vcAll_eq
  simp only [vcAll, List.all_eq_true, List.mem_range] at h
  have h' := h l (by omega) m (by omega) d (by omega)
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
    decide_eq_true_eq] at h'
  rw [← vcFc_eq]
  rcases h' with (h' | h') | h' <;> first | exact h' | omega

theorem vc_real (T C a b : ℕ) (ha : 0 < a) (hC : 0 < C)
    (h : T * a ^ 12 ≤ 2 * C * (a - b) ^ 12) :
    (T : ℝ) / C ≤ 2 * Real.exp (-((b : ℝ) / a * 12)) := by
  have hCr : (0 : ℝ) < C := by exact_mod_cast hC
  have har : (0 : ℝ) < a := by exact_mod_cast ha
  rcases Nat.lt_or_ge a b with hab | hab
  · have : a - b = 0 := by omega
    rw [this] at h
    have hT : T = 0 := by
      have : 0 < a ^ 12 := pow_pos ha 12
      simp at h
      rcases h with h | h
      · exact h
      · omega
    subst hT
    simp only [Nat.cast_zero, zero_div]
    positivity
  · have hexp : ((1 - (b : ℝ) / a)) ^ 12 ≤ Real.exp (-((b : ℝ) / a * 12)) := by
      have h0 : 0 ≤ 1 - (b : ℝ) / a := by
        rw [sub_nonneg, div_le_one har]; exact_mod_cast hab
      calc (1 - (b : ℝ) / a) ^ 12 ≤ Real.exp (-((b : ℝ) / a)) ^ 12 := by
            apply pow_le_pow_left₀ h0
            have := Real.add_one_le_exp (-((b : ℝ) / a))
            linarith
        _ = Real.exp (-((b : ℝ) / a * 12)) := by
            rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hcast : (T : ℝ) * a ^ 12 ≤ 2 * C * ((a : ℝ) - b) ^ 12 := by
      have := (Nat.cast_le (α := ℝ)).mpr h
      push_cast [Nat.cast_sub hab] at this
      exact this
    have e1 : (1 - (b : ℝ) / a) = ((a : ℝ) - b) / a := by field_simp
    rw [e1, div_pow] at hexp
    rw [div_le_iff₀ hCr]
    have ha12 : (0 : ℝ) < (a : ℝ) ^ 12 := by positivity
    have : (T : ℝ) ≤ 2 * C * (((a : ℝ) - b) ^ 12 / a ^ 12) := by
      rw [mul_div_assoc', le_div_iff₀ ha12]; exact hcast
    nlinarith [hexp]

theorem solution (l m : ℕ) (ε : ℝ) (hl : 1 ≤ l) (hl20 : l ≤ 20)
    (hm : m ≤ 2 * l) (hε : 0 < ε) :
    (∑ k ∈ (Finset.range (l + 1)).filter (fun k : ℕ => ε / 2 ≤ |(2 * (k : ℝ) - (m : ℝ)) / (l : ℝ)|),
        ((m.choose k * (2 * l - m).choose (l - k) : ℕ) : ℝ)) / ((2 * l).choose l : ℝ)
      ≤ 2 * Real.exp (-(ε ^ 2 * l / 8)) := by
  have hlr : (0 : ℝ) < l := by exact_mod_cast hl
  have hC : 0 < (2 * l).choose l := Nat.choose_pos (by omega)
  have hCr : (0 : ℝ) < ((2 * l).choose l : ℝ) := by exact_mod_cast hC
  set d := ⌈ε * l / 2⌉₊ with hd_def
  have hd1 : ε * l / 2 ≤ d := Nat.le_ceil _
  have hsub : (Finset.range (l + 1)).filter
        (fun k : ℕ => ε / 2 ≤ |(2 * (k : ℝ) - (m : ℝ)) / (l : ℝ)|) ⊆
      (Finset.range (l + 1)).filter (fun k => d + m ≤ 2 * k ∨ d + 2 * k ≤ m) := by
    intro k hk
    simp only [Finset.mem_filter] at hk ⊢
    refine ⟨hk.1, ?_⟩
    have h2 := hk.2
    rw [abs_div, abs_of_pos hlr, le_div_iff₀ hlr] at h2
    have h3 : ε * l / 2 ≤ |2 * (k : ℝ) - m| := by linarith
    rcases le_total m (2 * k) with hmk | hmk
    · left
      have e : |2 * (k : ℝ) - m| = ((2 * k - m : ℕ) : ℝ) := by
        rw [Nat.cast_sub hmk, abs_of_nonneg] <;> push_cast
        · ring
        · have : (m : ℝ) ≤ 2 * k := by exact_mod_cast hmk
          linarith
      rw [e] at h3
      have := Nat.ceil_le.mpr h3
      omega
    · right
      have e : |2 * (k : ℝ) - m| = ((m - 2 * k : ℕ) : ℝ) := by
        rw [Nat.cast_sub hmk, abs_of_nonpos] <;> push_cast
        · ring
        · have : 2 * (k : ℝ) ≤ m := by exact_mod_cast hmk
          linarith
      rw [e] at h3
      have := Nat.ceil_le.mpr h3
      omega
  have hle1 : (∑ k ∈ (Finset.range (l + 1)).filter
        (fun k : ℕ => ε / 2 ≤ |(2 * (k : ℝ) - (m : ℝ)) / (l : ℝ)|),
        ((m.choose k * (2 * l - m).choose (l - k) : ℕ) : ℝ)) ≤ (vcT l m d : ℝ) := by
    unfold vcT
    simp only [vcFc_eq]
    push_cast
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hexp : 2 * Real.exp (-((d * d : ℕ) : ℝ) / ((24 * l : ℕ) : ℝ) * 12) ≤
      2 * Real.exp (-(ε ^ 2 * l / 8)) := by
    gcongr
    push_cast
    have hε2 : ε ≤ 2 * d / l := by rw [le_div_iff₀ hlr]; linarith
    have hε3 : ε ^ 2 ≤ (2 * d / l) ^ 2 := pow_le_pow_left₀ hε.le hε2 2
    have : ε ^ 2 * l / 8 ≤ (2 * d / l) ^ 2 * l / 8 := by gcongr
    have e : (2 * (d : ℝ) / l) ^ 2 * l / 8 = (d * d) / (24 * l) * 12 := by
      field_simp; ring
    rw [neg_div, neg_mul]
    linarith
  calc _ ≤ (vcT l m d : ℝ) / ((2 * l).choose l : ℝ) := by gcongr
    _ ≤ 2 * Real.exp (-((d * d : ℕ) : ℝ) / ((24 * l : ℕ) : ℝ) * 12) := by
        rcases le_or_gt d (2 * l) with hd | hd
        · have := vc_real (vcT l m d) ((2 * l).choose l) (24 * l) (d * d) (by omega) hC
            (vc_nat l m d hl hl20 hm hd)
          rw [neg_div, neg_mul]; exact this
        · have : vcT l m d = 0 := by
            unfold vcT
            apply Finset.sum_eq_zero
            intro k hk
            simp only [Finset.mem_filter, Finset.mem_range] at hk
            omega
          rw [this]; simp only [Nat.cast_zero, zero_div]; positivity
    _ ≤ _ := hexp
