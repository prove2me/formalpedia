-- Prove2me | solution 1 for AirrW2StarMonogamy.polymatroid_lp_ratio_4_minus_2sqrt2
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-19T09:29:31.25064+00:00
-- url     : https://prove2.me/submissions/cd8f86e5-58f3-410d-863f-ca2f331f5e0e

import Mathlib
import Definitions.hex_1c.hex_dd.Def_AirrW2StarMonogamy
set_option autoImplicit false

open Finset
open AirrW2StarMonogamy

namespace AirrW2StarMonogamy

lemma sm_normSq_succ {k : ℕ} (v : Fin (k + 1) → ℝ) :
    normSq v = v 0 ^ 2 + ∑ j : Fin k, v j.succ ^ 2 := by
  unfold normSq; rw [Fin.sum_univ_succ]

lemma sm_Q_smul {k : ℕ} (w : Fin k → ℝ) (c : ℝ) (v : Fin (k + 1) → ℝ) :
    starHalfLapQuad w (c • v) = c ^ 2 * starHalfLapQuad w v := by
  unfold starHalfLapQuad
  simp only [Pi.smul_apply, smul_eq_mul]
  have : ∑ j : Fin k, w j * (c * v 0 - c * v j.succ) ^ 2
      = c ^ 2 * ∑ j : Fin k, w j * (v 0 - v j.succ) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [this]; ring

lemma sm_norm_smul {k : ℕ} (c : ℝ) (v : Fin (k + 1) → ℝ) :
    normSq (c • v) = c ^ 2 * normSq v := by
  unfold normSq
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by ring)

lemma sm_bdd {k : ℕ} (w : Fin k → ℝ) (hw : ∀ j, 0 ≤ w j) (v : Fin (k + 1) → ℝ)
    (hv : normSq v = 1) : starHalfLapQuad w v ≤ ∑ j, w j := by
  unfold starHalfLapQuad
  have h1 : ∀ j : Fin k, w j * (v 0 - v j.succ) ^ 2 ≤ w j * 2 := by
    intro j
    have h2 : v j.succ ^ 2 ≤ ∑ j : Fin k, v j.succ ^ 2 :=
      Finset.single_le_sum (f := fun j : Fin k => v j.succ ^ 2) (fun i _ => sq_nonneg _)
        (Finset.mem_univ j)
    have h3 := sm_normSq_succ v
    apply mul_le_mul_of_nonneg_left _ (hw j)
    nlinarith [sq_nonneg (v 0 + v j.succ)]
  have := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => h1 j)
  rw [← Finset.sum_mul] at this
  linarith

lemma sm3_lam_ge {k : ℕ} (w : Fin k → ℝ) (hw : ∀ j, 0 ≤ w j) (v : Fin (k + 1) → ℝ) (μ : ℝ)
    (hn : 0 < normSq v) (h : μ * normSq v ≤ starHalfLapQuad w v) : μ ≤ lambdaStar w := by
  set n := normSq v with hndef
  set c : ℝ := 1 / Real.sqrt n with hcdef
  have hc : c ^ 2 * n = 1 := by
    rw [hcdef, div_pow, Real.sq_sqrt hn.le]; field_simp
  have hu : normSq (c • v) = 1 := by rw [sm_norm_smul, ← hndef]; exact hc
  have hbdd : BddAbove { r : ℝ | ∃ v : Fin (k + 1) → ℝ, normSq v = 1 ∧ r = starHalfLapQuad w v } := by
    refine ⟨∑ j, w j, ?_⟩
    rintro r ⟨u, hu1, rfl⟩
    exact sm_bdd w hw u hu1
  have hle : starHalfLapQuad w (c • v) ≤ lambdaStar w :=
    le_csSup hbdd ⟨c • v, hu, rfl⟩
  rw [sm_Q_smul] at hle
  have : μ = c ^ 2 * (μ * n) := by linear_combination (-μ) * hc
  have h2 : c ^ 2 * (μ * n) ≤ c ^ 2 * starHalfLapQuad w v :=
    mul_le_mul_of_nonneg_left h (sq_nonneg c)
  linarith

/-- two-vector test: value of the quadratic form -/
lemma sm3_quad2 {k : ℕ} (w : Fin k → ℝ) (i : Fin k) (p q : ℝ) :
    starHalfLapQuad w (Fin.cons p (fun j => if j = i then q else 0) : Fin (k + 1) → ℝ)
      = (1 / 2 : ℝ) * ((∑ j, w j) * p ^ 2 + w i * ((p - q) ^ 2 - p ^ 2)) := by
  unfold starHalfLapQuad
  congr 1
  have : ∀ j : Fin k, w j * ((Fin.cons p (fun j => if j = i then q else 0) : Fin (k + 1) → ℝ) 0
      - (Fin.cons p (fun j => if j = i then q else 0) : Fin (k + 1) → ℝ) j.succ) ^ 2
      = w j * p ^ 2 + (if j = i then w j * ((p - q) ^ 2 - p ^ 2) else 0) := by
    intro j
    simp only [Fin.cons_zero, Fin.cons_succ]
    by_cases h : j = i
    · subst h; simp; ring
    · simp [h]
  rw [Finset.sum_congr rfl (fun j _ => this j), Finset.sum_add_distrib, ← Finset.sum_mul]
  simp

lemma sm3_norm2 {k : ℕ} (i : Fin k) (p q : ℝ) :
    normSq (Fin.cons p (fun j => if j = i then q else 0) : Fin (k + 1) → ℝ) = p ^ 2 + q ^ 2 := by
  rw [sm_normSq_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  have : ∀ j : Fin k, (if j = i then q else 0) ^ 2 = if j = i then q ^ 2 else 0 := by
    intro j; split_ifs <;> simp
  simp [this]

lemma sm3_exists_pq (m s r : ℝ) (hm : 0 ≤ m) (hs : 0 ≤ s) (hr : r * r = 2) :
    ∃ p q : ℝ, 0 < p ^ 2 + q ^ 2 ∧
      ((2 * m + s) * (2 + r) / 8) * (p ^ 2 + q ^ 2)
        ≤ (1 / 2 : ℝ) * ((m + s) * p ^ 2 + m * ((p - q) ^ 2 - p ^ 2)) := by
  set μ : ℝ := (2 * m + s) * (2 + r) / 8 with hμ
  set A : ℝ := (m + s) / 2 - μ with hA
  by_cases hA0 : 0 ≤ A
  · refine ⟨1, 0, by norm_num, ?_⟩
    nlinarith
  · rw [not_le] at hA0
    have hAC : A * (m / 2 - μ) - (m / 2) ^ 2 ≤ 0 := by
      have : A * (m / 2 - μ) - (m / 2) ^ 2
          = -(m - s / 2) ^ 2 / 8 + ((2 * m + s) / 2) ^ 2 / 16 * (r * r - 2) := by
        rw [hA, hμ]; ring
      rw [this, hr]; nlinarith [sq_nonneg (m - s / 2)]
    refine ⟨m / 2, A, by nlinarith [sq_nonneg (m / 2)], ?_⟩
    have key : (1 / 2 : ℝ) * ((m + s) * (m / 2) ^ 2 + m * ((m / 2 - A) ^ 2 - (m / 2) ^ 2))
        - μ * ((m / 2) ^ 2 + A ^ 2) = A * (A * (m / 2 - μ) - (m / 2) ^ 2) := by
      rw [hA]; ring
    nlinarith [mul_nonneg_of_nonpos_of_nonpos hA0.le hAC]

lemma sm3_upper_lp {k : ℕ} (w x : Fin k → ℝ) (hw : ∀ j, 0 ≤ w j) (hx : InPolymatroidStarLP x)
    (i : Fin k) (hi : ∀ j, w j ≤ w i) :
    ∑ j, w j * x j ≤ (1 / 2 : ℝ) * (∑ j, w j + w i) := by
  have h1 : ∀ j, w j * x j ≤ w j / 2 + w i * max (x j - 1 / 2) 0 := by
    intro j
    have hm : x j - 1 / 2 ≤ max (x j - 1 / 2) 0 := le_max_left _ _
    have hm0 : 0 ≤ max (x j - 1 / 2) 0 := le_max_right _ _
    nlinarith [hw j, hi j, mul_le_mul_of_nonneg_left hm (hw j),
      mul_le_mul_of_nonneg_right (hi j) hm0]
  have h2 := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin k))) => h1 j)
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum] at h2
  have h3 : ∑ j, max (x j - 1 / 2) 0 ≤ 1 / 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => 0 < x j - 1 / 2)]
    have e1 : ∑ j ∈ Finset.univ.filter (fun j => 0 < x j - 1 / 2), max (x j - 1 / 2) 0
        = ∑ j ∈ Finset.univ.filter (fun j => 0 < x j - 1 / 2), (x j - 1 / 2) :=
      Finset.sum_congr rfl (fun j hj => by
        have := (Finset.mem_filter.mp hj).2; exact max_eq_left this.le)
    have e2 : ∑ j ∈ Finset.univ.filter (fun j => ¬ 0 < x j - 1 / 2), max (x j - 1 / 2) 0 = 0 :=
      Finset.sum_eq_zero (fun j hj => by
        have := (Finset.mem_filter.mp hj).2; exact max_eq_right (not_lt.mp this))
    rw [e1, e2, add_zero]
    set P := Finset.univ.filter (fun j => 0 < x j - 1 / 2)
    by_cases hP : P.Nonempty
    · have := hx.2 P hP
      rw [Finset.sum_sub_distrib]
      simp only [Finset.sum_const, nsmul_eq_mul]
      nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hP
      rw [hP]; simp
  have h4 : 0 ≤ w i := le_trans (hw i) le_rfl
  nlinarith

lemma sm3_part1 (k : ℕ) (hk : 1 ≤ k) (w x : Fin k → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hx : InPolymatroidStarLP x) :
    ∑ j : Fin k, w j * x j ≤ (4 - 2 * Real.sqrt 2) * lambdaStar w := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ w hne
  have hi' : ∀ j, w j ≤ w i := fun j => hi j (Finset.mem_univ j)
  have hA := sm3_upper_lp w x hw hx i hi'
  set r := Real.sqrt 2 with hr
  have hrr : r * r = 2 := Real.mul_self_sqrt (by norm_num)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r < 2 := by nlinarith
  have hsle : w i ≤ ∑ j, w j :=
    Finset.single_le_sum (f := w) (fun j _ => hw j) (Finset.mem_univ i)
  obtain ⟨p, q, hpq, hmain⟩ := sm3_exists_pq (w i) (∑ j, w j - w i) r (hw i) (by linarith) hrr
  have hge := sm3_lam_ge w hw (Fin.cons p (fun j => if j = i then q else 0)) _
    (by rw [sm3_norm2]; exact hpq)
    (by rw [sm3_norm2, sm3_quad2]; convert hmain using 2 <;> ring_nf)
  have : (∑ j, w j + w i) * (2 + r) / 8 ≤ lambdaStar w := by
    convert hge using 2; ring
  have h5 := mul_le_mul_of_nonneg_left this (by linarith : (0:ℝ) ≤ 4 - 2 * r)
  have h6 : (4 - 2 * r) * ((∑ j, w j + w i) * (2 + r) / 8) = (∑ j, w j + w i) / 2 := by
    linear_combination (-(∑ j, w j + w i) / 4) * hrr
  linarith


end AirrW2StarMonogamy

namespace SM2Aux

lemma normSq_eq {k : ℕ} (v : Fin (k + 1) → ℝ) :
    normSq v = v 0 ^ 2 + ∑ j : Fin k, v j.succ ^ 2 := by
  unfold normSq; rw [Fin.sum_univ_succ]

lemma quad_scale {k : ℕ} (w : Fin k → ℝ) (v : Fin (k + 1) → ℝ) (c : ℝ) :
    starHalfLapQuad w (fun i => c * v i) = c ^ 2 * starHalfLapQuad w v := by
  unfold starHalfLapQuad
  have h : ∀ j : Fin k, w j * (c * v 0 - c * v j.succ) ^ 2 = c ^ 2 * (w j * (v 0 - v j.succ) ^ 2) := by
    intro j; ring
  simp only [h, ← Finset.mul_sum]
  ring

lemma normSq_scale {k : ℕ} (v : Fin (k + 1) → ℝ) (c : ℝ) :
    normSq (fun i => c * v i) = c ^ 2 * normSq v := by
  unfold normSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => by ring)

lemma alg (lam w v0 v : ℝ) (h : lam - w / 2 ≠ 0) :
    (lam - w / 2) * (v + (w / 2) * v0 / (lam - w / 2)) ^ 2
      = (lam * v ^ 2 - (1 / 2) * (w * (v0 - v) ^ 2))
        + lam * (w / (2 * lam - w)) * v0 ^ 2 := by
  obtain ⟨d, rfl⟩ : ∃ d, lam = d + w / 2 := ⟨lam - w / 2, by ring⟩
  have hd : d ≠ 0 := by intro h0; apply h; rw [h0]; ring
  have e : 2 * (d + w / 2) - w = 2 * d := by ring
  have e2 : d + w / 2 - w / 2 = d := by ring
  rw [e, e2]
  field_simp
  ring

lemma upper {k : ℕ} (w : Fin k → ℝ) (hw : ∀ j, 0 < w j) (lam : ℝ)
    (hl : ∀ j, w j / 2 < lam) (hs : ∑ j : Fin k, w j / (2 * lam - w j) = 1)
    (v : Fin (k + 1) → ℝ) : starHalfLapQuad w v ≤ lam * normSq v := by
  have hd : ∀ j, 0 < lam - w j / 2 := fun j => by linarith [hl j]
  have hd2 : ∀ j, 0 < 2 * lam - w j := fun j => by linarith [hl j]
  have hterm : ∀ j : Fin k,
      (lam - w j / 2) * (v j.succ + (w j / 2) * v 0 / (lam - w j / 2)) ^ 2
        = (lam * v j.succ ^ 2 - (1 / 2) * (w j * (v 0 - v j.succ) ^ 2))
          + lam * (w j / (2 * lam - w j)) * v 0 ^ 2 := by
    intro j
    exact alg lam (w j) (v 0) (v j.succ) (hd j).ne'
  have hsum := Finset.sum_congr (rfl : (univ : Finset (Fin k)) = univ) (fun j _ => hterm j)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.sum_mul, ← Finset.mul_sum, hs] at hsum
  have hnn : 0 ≤ ∑ j : Fin k, (lam - w j / 2) * (v j.succ + (w j / 2) * v 0 / (lam - w j / 2)) ^ 2 :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (hd j).le (sq_nonneg _))
  rw [normSq_eq]
  unfold starHalfLapQuad
  nlinarith [hsum, hnn]

lemma attained {k : ℕ} (w : Fin k → ℝ) (hw : ∀ j, 0 < w j) (lam : ℝ)
    (hl : ∀ j, w j / 2 < lam) (hs : ∑ j : Fin k, w j / (2 * lam - w j) = 1) :
    ∃ v : Fin (k + 1) → ℝ, normSq v = 1 ∧ starHalfLapQuad w v = lam := by
  have hd : ∀ j, 0 < lam - w j / 2 := fun j => by linarith [hl j]
  let u : Fin (k + 1) → ℝ := Fin.cons 1 (fun j => -(w j / 2) / (lam - w j / 2))
  have hu0 : u 0 = 1 := rfl
  have hus : ∀ j : Fin k, u j.succ = -(w j / 2) / (lam - w j / 2) := fun j => rfl
  have hpos : 0 < normSq u := by
    rw [normSq_eq, hu0]
    have : 0 ≤ ∑ j : Fin k, u j.succ ^ 2 := Finset.sum_nonneg (fun j _ => sq_nonneg _)
    nlinarith
  have hupper := upper w hw lam hl hs u
  -- equality for u
  have heq : starHalfLapQuad w u = lam * normSq u := by
    have hd2 : ∀ j, 0 < 2 * lam - w j := fun j => by linarith [hl j]
    have hterm : ∀ j : Fin k,
        (lam - w j / 2) * (u j.succ + (w j / 2) * u 0 / (lam - w j / 2)) ^ 2 = 0 := by
      intro j
      rw [hus, hu0]
      have h1 := (hd j).ne'
      field_simp
      ring
    have hterm' : ∀ j : Fin k,
      (lam - w j / 2) * (u j.succ + (w j / 2) * u 0 / (lam - w j / 2)) ^ 2
        = (lam * u j.succ ^ 2 - (1 / 2) * (w j * (u 0 - u j.succ) ^ 2))
          + lam * (w j / (2 * lam - w j)) * u 0 ^ 2 := by
      intro j
      exact alg lam (w j) (u 0) (u j.succ) (hd j).ne'
    have hsum := Finset.sum_congr (rfl : (univ : Finset (Fin k)) = univ) (fun j _ => hterm' j)
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.sum_mul, ← Finset.mul_sum, hs] at hsum
    have h0 : ∑ j : Fin k, (lam - w j / 2) * (u j.succ + (w j / 2) * u 0 / (lam - w j / 2)) ^ 2 = 0 :=
      Finset.sum_eq_zero (fun j _ => hterm j)
    rw [normSq_eq]
    unfold starHalfLapQuad
    nlinarith [hsum, h0]
  set s := Real.sqrt (normSq u) with hs'
  have hspos : 0 < s := Real.sqrt_pos.mpr hpos
  have hss : s ^ 2 = normSq u := Real.sq_sqrt hpos.le
  refine ⟨fun i => (1 / s) * u i, ?_, ?_⟩
  · rw [normSq_scale, ← hss]; field_simp
  · rw [quad_scale, heq, ← hss]; field_simp

lemma mono {k : ℕ} (hk : 1 ≤ k) (w : Fin k → ℝ) (hw : ∀ j, 0 < w j) (a b : ℝ)
    (ha : ∀ j, w j / 2 < a) (hb : ∀ j, w j / 2 < b) (hab : a < b) :
    ∑ j : Fin k, w j / (2 * b - w j) < ∑ j : Fin k, w j / (2 * a - w j) := by
  have hne : (univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, mem_univ _⟩
  refine Finset.sum_lt_sum_of_nonempty hne (fun j _ => ?_)
  have h1 : 0 < 2 * a - w j := by linarith [ha j]
  have h2 : 0 < 2 * b - w j := by linarith [hb j]
  exact div_lt_div_of_pos_left (hw j) h1 (by linarith)

lemma uniq {k : ℕ} (hk : 1 ≤ k) (w : Fin k → ℝ) (hw : ∀ j, 0 < w j) (a b : ℝ)
    (ha : ∀ j, w j / 2 < a) (hb : ∀ j, w j / 2 < b)
    (hsa : ∑ j : Fin k, w j / (2 * a - w j) = 1) (hsb : ∑ j : Fin k, w j / (2 * b - w j) = 1) :
    a = b := by
  rcases lt_trichotomy a b with h | h | h
  · have := mono hk w hw a b ha hb h; linarith
  · exact h
  · have := mono hk w hw b a hb ha h; linarith

lemma exists_root {k : ℕ} (hk : 1 ≤ k) (w : Fin k → ℝ) (hw : ∀ j, 0 < w j) :
    ∃ lam : ℝ, (∀ j, w j / 2 < lam) ∧ ∑ j : Fin k, w j / (2 * lam - w j) = 1 := by
  have hne : (univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, mem_univ _⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image univ w hne
  set S := ∑ j : Fin k, w j with hS
  have hwi : w i ≤ S := Finset.single_le_sum (f := w) (fun j _ => (hw j).le) (mem_univ i)
  have hwj : ∀ j, w j ≤ S := fun j => Finset.single_le_sum (f := w) (fun j _ => (hw j).le) (mem_univ j)
  let g : ℝ → ℝ := fun t => ∑ j : Fin k, w j / (2 * t - w j)
  have hcont : ContinuousOn g (Set.Icc (w i) S) := by
    refine continuousOn_finset_sum _ (fun j _ => ?_)
    refine ContinuousOn.div continuousOn_const (by fun_prop) (fun t ht => ?_)
    have := hi j (mem_univ j)
    have := ht.1
    have := hw i
    have := hw j
    linarith
  have hgl : 1 ≤ g (w i) := by
    have : w i / (2 * w i - w i) = 1 := by
      have := (hw i).ne'
      field_simp; ring
    calc (1:ℝ) = w i / (2 * w i - w i) := this.symm
      _ ≤ g (w i) := by
        refine Finset.single_le_sum (f := fun j => w j / (2 * w i - w j)) (fun j _ => ?_) (mem_univ i)
        have := hi j (mem_univ j)
        have := hw j
        have : 0 < 2 * w i - w j := by linarith [hw i]
        positivity
  have hgr : g S ≤ 1 := by
    have : ∀ j, w j / (2 * S - w j) ≤ w j / S := by
      intro j
      have hSpos : 0 < S := lt_of_lt_of_le (hw i) hwi
      have h1 : 0 < 2 * S - w j := by linarith [hwj j]
      exact div_le_div_of_nonneg_left (hw j).le hSpos (by linarith [hwj j])
    calc g S ≤ ∑ j : Fin k, w j / S := Finset.sum_le_sum (fun j _ => this j)
      _ = 1 := by
        rw [← Finset.sum_div]
        have hSpos : 0 < S := lt_of_lt_of_le (hw i) hwi
        exact div_self hSpos.ne'
  have hle : w i ≤ S := hwi
  obtain ⟨t, ht, htg⟩ := intermediate_value_Icc' hle hcont ⟨hgr, hgl⟩
  refine ⟨t, fun j => ?_, htg⟩
  have := hi j (mem_univ j)
  have := ht.1
  have := hw j
  linarith

theorem main (k : ℕ) (hk : 1 ≤ k) (w : Fin k → ℝ) (hw : ∀ j, 0 < w j) :
    (∀ j : Fin k, w j / 2 < lambdaStar w) ∧
    (∑ j : Fin k, w j / (2 * lambdaStar w - w j) = 1) ∧
    (∀ lam : ℝ, (∀ j, w j / 2 < lam) → (∑ j : Fin k, w j / (2 * lam - w j) = 1) → lam = lambdaStar w) := by
  obtain ⟨l0, hl0, hs0⟩ := exists_root hk w hw
  have hgreat : IsGreatest { r : ℝ | ∃ v : Fin (k + 1) → ℝ, normSq v = 1 ∧ r = starHalfLapQuad w v } l0 := by
    refine ⟨?_, ?_⟩
    · obtain ⟨v, h1, h2⟩ := attained w hw l0 hl0 hs0
      exact ⟨v, h1, h2.symm⟩
    · rintro r ⟨v, h1, rfl⟩
      have := upper w hw l0 hl0 hs0 v
      rw [h1] at this; linarith
  have hL : lambdaStar w = l0 := hgreat.csSup_eq
  rw [hL]
  exact ⟨hl0, hs0, fun lam h1 h2 => uniq hk w hw lam l0 h1 hl0 h2 hs0⟩

end SM2Aux

namespace AirrW2StarMonogamy

lemma sm3_tight_lp (n : ℕ) :
    InPolymatroidStarLP (Fin.cons (1 : ℝ) (fun _ : Fin n => (1 / 2 : ℝ)) : Fin (n + 1) → ℝ) := by
  have hx : ∀ j : Fin (n + 1), (Fin.cons (1 : ℝ) (fun _ : Fin n => (1 / 2 : ℝ)) : Fin (n + 1) → ℝ) j
      ≤ 1 / 2 + (if j = 0 then 1 / 2 else 0) := by
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp; norm_num
    · simp
  refine ⟨fun j => ?_, fun S hS => ?_⟩
  · refine Fin.cases ?_ (fun i => ?_) j
    · simp
    · simp; norm_num
  · have h1 := Finset.sum_le_sum (fun j (_ : j ∈ S) => hx j)
    rw [Finset.sum_add_distrib] at h1
    simp only [Finset.sum_const, nsmul_eq_mul] at h1
    have h2 : ∑ j ∈ S, (if j = (0 : Fin (n + 1)) then (1 / 2 : ℝ) else 0) ≤ 1 / 2 := by
      rw [Finset.sum_ite_eq']; split_ifs <;> norm_num
    nlinarith

lemma sm3_part2 (ε : ℝ) (hε : 0 < ε) : ∃ (k : ℕ) (w x : Fin k → ℝ),
      1 ≤ k ∧ (∀ j, 0 ≤ w j) ∧ InPolymatroidStarLP x ∧
      (4 - 2 * Real.sqrt 2 - ε) * lambdaStar w < ∑ j : Fin k, w j * x j := by
  set r := Real.sqrt 2 with hr
  have hrr : r * r = 2 := Real.mul_self_sqrt (by norm_num)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr1 : 1 < r := by nlinarith
  have hr2 : r < 2 := by nlinarith
  set e := min ε 1 with he
  have he0 : 0 < e := lt_min hε one_pos
  have he1 : e ≤ 1 := min_le_right _ _
  have hee : e ≤ ε := min_le_left _ _
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / e)
  have hn0 : (0 : ℝ) < n := lt_trans (by positivity) hn
  set a : ℝ := 2 / n with ha
  have ha0 : 0 < a := by positivity
  have hae : a < e := by
    rw [ha, div_lt_iff₀ hn0]
    rw [div_lt_iff₀ he0] at hn; linarith
  have hna : (n : ℝ) * a = 2 := by rw [ha]; field_simp
  have hnpos : 1 ≤ n := by
    by_contra h
    have : n = 0 := by omega
    rw [this] at hn0; simp at hn0
  let w : Fin (n + 1) → ℝ := Fin.cons 1 (fun _ => a)
  let x : Fin (n + 1) → ℝ := Fin.cons 1 (fun _ => 1 / 2)
  have hw : ∀ j, 0 < w j := fun j => by
    refine Fin.cases ?_ (fun i => ?_) j
    · show (0:ℝ) < 1; exact one_pos
    · show 0 < a; exact ha0
  refine ⟨n + 1, w, x, by omega, fun j => (hw j).le, sm3_tight_lp n, ?_⟩
  have hsum : ∑ j, w j * x j = 2 := by
    rw [Fin.sum_univ_succ]
    simp only [w, x, Fin.cons_zero, Fin.cons_succ, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    linear_combination (1 / 2 : ℝ) * hna
  obtain ⟨h1, h2, -⟩ := SM2Aux.main (n + 1) (by omega) w hw
  set l := lambdaStar w with hl
  have hl0 : 1 / 2 < l := by have := h1 0; simpa [w] using this
  have hla : a / 2 < l := h1 (Fin.succ (⟨0, hnpos⟩ : Fin n))
  rw [Fin.sum_univ_succ] at h2
  simp only [w, Fin.cons_zero, Fin.cons_succ, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h2
  have hd1 : 0 < 2 * l - 1 := by linarith
  have hd2 : 0 < 2 * l - a := by linarith
  have h3 : 1 / (2 * l - 1) + 2 / (2 * l - a) = 1 := by
    have : (n : ℝ) * (a / (2 * l - a)) = 2 / (2 * l - a) := by
      rw [← mul_div_assoc, hna]
    rw [← this]; exact h2
  have h4 : (2 * l - 2) ^ 2 = 2 + a * (2 * l - 2) := by
    field_simp at h3
    nlinarith
  have h5 : 2 * l - 2 ≤ r + a := by
    by_contra hc
    rw [not_le] at hc
    nlinarith
  rw [hsum]
  by_cases hc : 4 - 2 * r - ε ≤ 0
  · nlinarith
  · rw [not_le] at hc
    have : (4 - 2 * r - ε) * l ≤ (4 - 2 * r - e) * l :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h6 : (4 - 2 * r - e) * l ≤ (4 - 2 * r - e) * (1 + r / 2 + a / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith

end AirrW2StarMonogamy

theorem solution :
    (∀ (k : ℕ), 1 ≤ k → ∀ (w x : Fin k → ℝ), (∀ j, 0 ≤ w j) → AirrW2StarMonogamy.InPolymatroidStarLP x →
      ∑ j : Fin k, w j * x j ≤ (4 - 2 * Real.sqrt 2) * AirrW2StarMonogamy.lambdaStar w) ∧
    (∀ ε : ℝ, 0 < ε → ∃ (k : ℕ) (w x : Fin k → ℝ),
      1 ≤ k ∧ (∀ j, 0 ≤ w j) ∧ AirrW2StarMonogamy.InPolymatroidStarLP x ∧
      (4 - 2 * Real.sqrt 2 - ε) * AirrW2StarMonogamy.lambdaStar w < ∑ j : Fin k, w j * x j) :=
  ⟨fun k hk w x hw hx => AirrW2StarMonogamy.sm3_part1 k hk w x hw hx,
   fun ε hε => AirrW2StarMonogamy.sm3_part2 ε hε⟩
