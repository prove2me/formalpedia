-- Prove2me | solution 1 for KorbinEgorov2026.wave_exponential
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T00:31:30.839929+00:00
-- url     : https://prove2.me/submissions/b1208712-4ca5-4ada-8694-026e1eb191bc

import Definitions.hex_5f.hex_f0.Def_KorbinEgorov2026_Defs
import Mathlib

open Polynomial Finset

lemma wexp_cubic_stable (b1 b2 b3 : ℝ) (h1 : 0 < b1) (h3 : 0 < b3) (h : b3 < b1 * b2)
    (z : ℂ) (hz : z ^ 3 + (b1 : ℂ) * z ^ 2 + (b2 : ℂ) * z + (b3 : ℂ) = 0) : z.re < 0 := by
  by_contra hx
  push_neg at hx
  have hre := congrArg Complex.re hz
  have him := congrArg Complex.im hz
  simp [pow_succ] at hre him
  have hb2 : 0 < b2 := by
    by_contra hb; push_neg at hb; nlinarith [mul_nonneg h1.le (neg_nonneg.mpr hb)]
  set x := z.re
  set y := z.im
  by_cases hy : y = 0
  · rw [hy] at hre
    nlinarith [mul_nonneg hx hx, mul_nonneg (mul_nonneg hx hx) hx, mul_nonneg h1.le (mul_nonneg hx hx), mul_nonneg hb2.le hx]
  · have hy2 : y ^ 2 = 3 * x ^ 2 + 2 * b1 * x + b2 := by
      have : y * (3 * x ^ 2 - y ^ 2 + 2 * b1 * x + b2) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd h0 hy
      · nlinarith
    have : -8 * x ^ 3 - 8 * b1 * x ^ 2 - (2 * b2 + 2 * b1 ^ 2) * x - (b1 * b2 - b3) = 0 := by
      nlinarith
    nlinarith [mul_nonneg hx hx, mul_nonneg (mul_nonneg hx hx) hx, mul_nonneg h1.le (mul_nonneg hx hx), mul_nonneg hb2.le hx, mul_nonneg (sq_nonneg b1) hx]

lemma wexp_real_root (a1 a2 a3 : ℝ) : ∃ r : ℝ, r ^ 3 + a1 * r ^ 2 + a2 * r + a3 = 0 := by
  set M : ℝ := 1 + |a1| + |a2| + |a3| with hM
  have hM1 : 1 ≤ M := by
    have := abs_nonneg a1; have := abs_nonneg a2; have := abs_nonneg a3; linarith
  have hc : Continuous fun x : ℝ => x ^ 3 + a1 * x ^ 2 + a2 * x + a3 := by fun_prop
  have h1 := neg_abs_le a1; have h2 := neg_abs_le a2; have h3 := neg_abs_le a3
  have h1' := le_abs_self a1; have h2' := le_abs_self a2; have h3' := le_abs_self a3
  have hlo : (fun x : ℝ => x ^ 3 + a1 * x ^ 2 + a2 * x + a3) (-M) ≤ 0 := by
    simp only
    have hA : |a1| * M ^ 2 ≥ -a1 * M ^ 2 := by nlinarith [sq_nonneg M]
    have e1 : a1 * M ^ 2 ≤ |a1| * M ^ 2 := by nlinarith [sq_nonneg M]
    have e2 : a2 * M ≥ -|a2| * M := by nlinarith
    have e3 : M ^ 3 = M * M ^ 2 := by ring
    nlinarith [sq_nonneg M, abs_nonneg a1, abs_nonneg a2, abs_nonneg a3, mul_nonneg (abs_nonneg a1) (sq_nonneg M)]
  have hhi : 0 ≤ (fun x : ℝ => x ^ 3 + a1 * x ^ 2 + a2 * x + a3) M := by
    simp only
    nlinarith [sq_nonneg M, abs_nonneg a1, abs_nonneg a2, abs_nonneg a3, mul_nonneg (abs_nonneg a1) (sq_nonneg M)]
  obtain ⟨r, _, hr⟩ := intermediate_value_Icc (by linarith : -M ≤ M) hc.continuousOn ⟨hlo, hhi⟩
  exact ⟨r, hr⟩

lemma wexp_nec (a1 a2 a3 : ℝ)
    (hs : ∀ z : ℂ, z ^ 3 + (a1 : ℂ) * z ^ 2 + (a2 : ℂ) * z + (a3 : ℂ) = 0 → z.re < 0) :
    0 < a3 ∧ 0 < a1 * a2 - a3 := by
  obtain ⟨r, hr⟩ := wexp_real_root a1 a2 a3
  have hr0 : r < 0 := by
    have := hs (r : ℂ) (by exact_mod_cast hr)
    simpa using this
  set b := a1 + r with hb
  set c := a2 + r * b with hc
  have ha3 : a3 = -r * c := by rw [hc, hb]; nlinarith
  have key : ∀ z : ℂ, z ^ 2 + (b : ℂ) * z + (c : ℂ) = 0 → z.re < 0 := by
    intro z hz
    apply hs
    have : z ^ 3 + (a1 : ℂ) * z ^ 2 + (a2 : ℂ) * z + (a3 : ℂ) =
        (z - r) * (z ^ 2 + (b : ℂ) * z + (c : ℂ)) := by
      have e1 : (a1 : ℂ) = b - r := by rw [hb]; push_cast; ring
      have e2 : (a2 : ℂ) = c - r * b := by rw [hc]; push_cast; ring
      have e3 : (a3 : ℂ) = -r * c := by rw [ha3]; push_cast; ring
      rw [e1, e2, e3]; ring
    rw [this, hz, mul_zero]
  have hbpos : 0 < b ∧ 0 < c := by
    by_contra hnot
    have hbc : b ≤ 0 ∨ c ≤ 0 := by
      by_cases h : 0 < b
      · right; by_contra h'; exact hnot ⟨h, not_le.mp h'⟩
      · left; exact not_lt.mp h
    by_cases hD : 0 ≤ b ^ 2 - 4 * c
    · have hsq := Real.sq_sqrt hD
      have hs0 := Real.sqrt_nonneg (b ^ 2 - 4 * c)
      have := key (((-b + Real.sqrt (b ^ 2 - 4 * c)) / 2 : ℝ) : ℂ) (by
        have : ((b : ℂ)) = (b : ℂ) := rfl
        have h2 : (((-b + Real.sqrt (b ^ 2 - 4 * c)) / 2 : ℝ) ^ 2 + b * ((-b + Real.sqrt (b ^ 2 - 4 * c)) / 2 : ℝ) + c : ℝ) = 0 := by nlinarith
        exact_mod_cast h2)
      simp only [Complex.ofReal_re] at this
      rcases hbc with h | h
      · linarith
      · have : b ≤ Real.sqrt (b ^ 2 - 4 * c) := by
          apply Real.le_sqrt_of_sq_le; nlinarith
        linarith
    · push_neg at hD
      obtain ⟨s, hs0, hss⟩ : ∃ s : ℝ, 0 ≤ s ∧ s * s = 4 * c - b * b :=
        ⟨Real.sqrt (4 * c - b ^ 2), Real.sqrt_nonneg _, by
          rw [pow_two]; exact Real.mul_self_sqrt (by nlinarith)⟩
      have := key (⟨-b / 2, s / 2⟩ : ℂ) (by
        apply Complex.ext <;> simp [pow_two] <;> nlinarith)
      simp at this
      rcases hbc with h | h
      · linarith
      · nlinarith
  obtain ⟨hb0, hc0⟩ := hbpos
  have e1 : a1 = b - r := by rw [hb]; ring
  have e2 : a2 = c - r * b := by rw [hc]; ring
  refine ⟨?_, ?_⟩
  · rw [ha3]; nlinarith
  · rw [e1, e2, ha3]
    have : (b - r) * (c - r * b) - -r * c = b * (c - r * b + r ^ 2) := by ring
    rw [this]
    apply mul_pos hb0
    nlinarith [mul_pos hb0 (neg_pos.mpr hr0), sq_nonneg r]

theorem solution (α β : ℝ) :
    KorbinEgorov2026.IsUniformlyHurwitz (KorbinEgorov2026.waveFamily α β) ↔ α < β ∧ β < 0 := by
  have hev : ∀ (q : Fin 3 → ℝ) (z : ℂ), KorbinEgorov2026.evalP q z =
      z ^ 3 + (q 0 : ℂ) * z ^ 2 + (q 1 : ℂ) * z + (q 2 : ℂ) := by
    intro q z
    simp [KorbinEgorov2026.evalP, Fin.sum_univ_three]
    ring
  have hlam : ∀ k : ℕ, 1 ≤ k → 1 ≤ KorbinEgorov2026.lam k := by
    intro k hk
    unfold KorbinEgorov2026.lam
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have : 1 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    nlinarith
  constructor
  · rintro ⟨δ, hδ, h⟩
    have hmem : (![-α, KorbinEgorov2026.lam 1, KorbinEgorov2026.lam 1 * (β - α)] : Fin 3 → ℝ)
        ∈ KorbinEgorov2026.waveFamily α β := ⟨1, le_refl _, rfl⟩
    have hs := fun z hz => lt_trans (h _ hmem z hz) (by linarith : -δ < 0)
    have := wexp_nec (-α) (KorbinEgorov2026.lam 1) (KorbinEgorov2026.lam 1 * (β - α)) (by
      intro z hz
      apply hs
      rw [hev]; simpa using hz)
    have hl := hlam 1 le_rfl
    obtain ⟨h1, h2⟩ := this
    constructor
    · by_contra hh; push_neg at hh; nlinarith
    · by_contra hh; push_neg at hh; nlinarith
  · rintro ⟨hab, hb⟩
    have ha : α < 0 := by linarith
    have hα2 : 0 < α ^ 2 := by nlinarith
    set δ : ℝ := min (min ((β - α) / 2) (-β / 4)) (-β / (8 * α ^ 2)) with hδdef
    have hδ1 : δ ≤ (β - α) / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
    have hδ2 : δ ≤ -β / 4 := le_trans (min_le_left _ _) (min_le_right _ _)
    have hδ3 : δ ≤ -β / (8 * α ^ 2) := min_le_right _ _
    have hδpos : 0 < δ := by
      refine lt_min (lt_min (by linarith) (by linarith)) (div_pos (by linarith) (by nlinarith))
    have hδ3' : 8 * α ^ 2 * δ ≤ -β := by
      have := (le_div_iff₀ (by positivity : 0 < 8 * α ^ 2)).mp hδ3
      linarith
    refine ⟨δ, hδpos, ?_⟩
    rintro q ⟨k, hk, rfl⟩ z hz
    have hl := hlam k hk
    set l := KorbinEgorov2026.lam k with hldef
    rw [hev] at hz
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons] at hz
    have hb1 : 0 < -3 * δ - α := by linarith
    have hb3 : 0 < -δ ^ 3 - α * δ ^ 2 + l * (β - α - δ) := by
      nlinarith [mul_pos hδpos hδpos, mul_pos (mul_pos hδpos hδpos) hδpos, mul_pos hδpos (sub_pos.mpr hab)]
    have hbb : -δ ^ 3 - α * δ ^ 2 + l * (β - α - δ) <
        (-3 * δ - α) * (3 * δ ^ 2 + 2 * α * δ + l) := by
      have e : (-3 * δ - α) * (3 * δ ^ 2 + 2 * α * δ + l) -
          (-δ ^ 3 - α * δ ^ 2 + l * (β - α - δ)) = l * (-2 * δ - β) - 2 * δ * (2 * δ + α) ^ 2 := by
        ring
      have h1 : l * (-2 * δ - β) ≥ 1 * (-β / 2) := by
        have : -2 * δ - β ≥ -β / 2 := by linarith
        nlinarith
      have h2 : 2 * δ * (2 * δ + α) ^ 2 ≤ 2 * δ * α ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        nlinarith
      nlinarith
    have := wexp_cubic_stable _ _ _ hb1 hb3 hbb (z + δ) (by
      have : (z + (δ:ℂ)) ^ 3 + ((-3 * δ - α : ℝ) : ℂ) * (z + δ) ^ 2 +
          ((3 * δ ^ 2 + 2 * α * δ + l : ℝ) : ℂ) * (z + δ) +
          ((-δ ^ 3 - α * δ ^ 2 + l * (β - α - δ) : ℝ) : ℂ) =
          z ^ 3 + ((-α : ℝ) : ℂ) * z ^ 2 + (l : ℂ) * z + ((l * (β - α) : ℝ) : ℂ) := by
        push_cast; ring
      rw [this]; exact hz)
    simp at this
    linarith
