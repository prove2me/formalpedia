-- Prove2me | solution 1 for MatMulPolyBarrier.Operational.proposition_5_8_iv
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T16:23:56.856488+00:00
-- url     : https://prove2.me/submissions/ac7518c3-8294-4883-8b70-29c333d03bb7

import Mathlib
import Definitions.hex_48.hex_55.Def_MatMulPolyBarrier_Operational_FExpr
import Definitions.hex_5b.hex_e5.Def_MatMulPolyBarrier_Operational_Fstar

set_option autoImplicit false

open MatMulPolyBarrier.Operational

namespace P2M_36376ca5

open MatMulPolyBarrier.Operational

lemma theta_lt_one {θ : Fin 3 → ℝ} (hθ : InTheta θ) (s : Fin 3) : θ s < 1 := by
  obtain ⟨hpos, hsum⟩ := hθ
  have h0 := hpos 0
  have h1 := hpos 1
  have h2 := hpos 2
  fin_cases s <;> simp <;> linarith

lemma pExp0 (θ : Fin 3 → ℝ) : pExp θ 0 = θ 0 / ((1 - θ 1) * (1 - θ 2)) := rfl
lemma pExp1 (θ : Fin 3 → ℝ) : pExp θ 1 = θ 1 / ((1 - θ 2) * (1 - θ 0)) := rfl

/-- The unified formula for `F⋆_θ(X, Y, X + Y - 1)`. -/
noncomputable def Phi (a b p q X Y : ℝ) : ℝ :=
  if (X - a) / (1 - a) ≤ (Y - b) / (1 - b) then
    ((X - a) / (1 - a)) ^ (1 - p) * (b * ((X - a) / (1 - a)) + (1 - b) * ((Y - b) / (1 - b))) ^ p
  else
    ((Y - b) / (1 - b)) ^ (1 - q) * (a * ((Y - b) / (1 - b)) + (1 - a) * ((X - a) / (1 - a))) ^ q

lemma F_eq (θ : Fin 3 → ℝ) (hθ : InTheta θ) (X Y : ℝ) (hX : 1 ≤ X) (hY : 1 ≤ Y) :
    FstarTriple θ ![X, Y, X + Y - 1] = Phi (θ 0) (θ 1) (pExp θ 0) (pExp θ 1) X Y := by
  have ha := theta_lt_one hθ 0
  have hb := theta_lt_one hθ 1
  have hc := theta_lt_one hθ 2
  have ha0 := hθ.1 0
  have hb0 := hθ.1 1
  have hc0 := hθ.1 2
  have hsum := hθ.2
  have ha' : (1 - θ 0) ≠ 0 := by linarith
  have hb' : (1 - θ 1) ≠ 0 := by linarith
  have hc' : (1 - θ 2) ≠ 0 := by linarith
  rcases eq_or_lt_of_le hY with hY1 | hY1
  · -- Y = 1
    subst hY1
    have hmax : maxIdx ![X, 1, X + 1 - 1] = 0 := by
      unfold maxIdx; simp [hX]
    have hA1 : Acoord θ ![X, 1, X + 1 - 1] 1 = 1 := by
      unfold Acoord; simp [hb']
    have hA2 : Acoord θ ![X, 1, X + 1 - 1] 2 = (X - θ 2) / (1 - θ 2) := by
      unfold Acoord; simp
    have hA2' : 1 ≤ (X - θ 2) / (1 - θ 2) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    have hI : idxI θ ![X, 1, X + 1 - 1] = 1 := by
      unfold idxI; rw [hmax, zero_add, zero_add, hA1, hA2]; simp [hA2']
    have hJ : idxJ θ ![X, 1, X + 1 - 1] = 2 := by
      unfold idxJ; rw [hmax, zero_add, zero_add, hA1, hA2]; simp [hA2']
    unfold FstarTriple
    rw [hI, hJ, hA1, hA2]
    have e1 : θ 2 * 1 + (1 - θ 2) * ((X - θ 2) / (1 - θ 2)) = X := by field_simp; ring
    rw [e1]
    unfold Phi
    have e2 : ((1:ℝ) - θ 1) / (1 - θ 1) = 1 := by field_simp
    rw [e2]
    split_ifs with h
    · have hX1 : X = 1 := by
        rw [div_le_one (by linarith)] at h; linarith
      subst hX1
      rw [div_self ha']
      simp
    · have e3 : θ 0 * 1 + (1 - θ 0) * ((X - θ 0) / (1 - θ 0)) = X := by field_simp; ring
      rw [e3]
  · rcases eq_or_lt_of_le hX with hX1 | hX1
    · -- X = 1, Y > 1
      subst hX1
      have hmax : maxIdx ![1, Y, 1 + Y - 1] = 1 := by
        unfold maxIdx; simp [not_le.mpr hY1]
      have hA0 : Acoord θ ![1, Y, 1 + Y - 1] 0 = 1 := by
        unfold Acoord; simp [ha']
      have hA2 : Acoord θ ![1, Y, 1 + Y - 1] 2 = (Y - θ 2) / (1 - θ 2) := by
        unfold Acoord; simp
      have hA2' : 1 < (Y - θ 2) / (1 - θ 2) := by
        rw [lt_div_iff₀ (by linarith)]; linarith
      have e11 : (1 : Fin 3) + 1 = 2 := rfl
      have e12 : (1 : Fin 3) + 2 = 0 := rfl
      have hI : idxI θ ![1, Y, 1 + Y - 1] = 0 := by
        unfold idxI; rw [hmax, e11, e12, hA0, hA2]; simp [not_le.mpr hA2']
      have hJ : idxJ θ ![1, Y, 1 + Y - 1] = 2 := by
        unfold idxJ; rw [hmax, e11, e12, hA0, hA2]; simp [not_le.mpr hA2']
      unfold FstarTriple
      rw [hI, hJ, hA0, hA2]
      have e1 : θ 2 * 1 + (1 - θ 2) * ((Y - θ 2) / (1 - θ 2)) = Y := by field_simp; ring
      rw [e1]
      unfold Phi
      have e2 : ((1:ℝ) - θ 0) / (1 - θ 0) = 1 := by field_simp
      rw [e2]
      have hle : (1:ℝ) ≤ (Y - θ 1) / (1 - θ 1) := by
        rw [le_div_iff₀ (by linarith)]; linarith
      rw [if_pos hle]
      have e3 : θ 1 * 1 + (1 - θ 1) * ((Y - θ 1) / (1 - θ 1)) = Y := by field_simp; ring
      rw [e3]
    · -- X > 1, Y > 1
      have hmax : maxIdx ![X, Y, X + Y - 1] = 2 := by
        unfold maxIdx
        have h1 : ¬ (X + Y - 1 ≤ X) := by intro h; linarith
        have h2 : ¬ (X + Y - 1 ≤ Y) := by intro h; linarith
        simp [h1, h2]
      have hA0 : Acoord θ ![X, Y, X + Y - 1] 0 = (X - θ 0) / (1 - θ 0) := by
        unfold Acoord; simp
      have hA1 : Acoord θ ![X, Y, X + Y - 1] 1 = (Y - θ 1) / (1 - θ 1) := by
        unfold Acoord; simp
      have e21 : (2 : Fin 3) + 1 = 0 := rfl
      have e22 : (2 : Fin 3) + 2 = 1 := rfl
      unfold FstarTriple idxI idxJ Phi
      rw [hmax, e21, e22, hA0, hA1]
      split_ifs with h
      · rw [hA0, hA1]
      · rw [hA0, hA1]

lemma amgm (w t : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (ht : 0 ≤ t) :
    t ^ (1 - w) ≤ w + (1 - w) * t := by
  have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := w) (w₂ := 1 - w) (p₁ := 1) (p₂ := t)
    hw0 (by linarith) zero_le_one ht (by ring)
  simpa using h

lemma brk (a b p q t : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : (1 - a) * q + (1 - b) * p = 1) (ht : 0 < t) :
    t ≤ (a + (1 - a) * t) ^ q * (b + (1 - b) * t) ^ p := by
  have h1 : t ^ ((1 - a) * q) ≤ (a + (1 - a) * t) ^ q := by
    rw [Real.rpow_mul ht.le]
    exact Real.rpow_le_rpow (Real.rpow_nonneg ht.le _) (amgm a t ha0 ha1 ht.le) hq
  have h2 : t ^ ((1 - b) * p) ≤ (b + (1 - b) * t) ^ p := by
    rw [Real.rpow_mul ht.le]
    exact Real.rpow_le_rpow (Real.rpow_nonneg ht.le _) (amgm b t hb0 hb1 ht.le) hp
  calc t = t ^ ((1 - a) * q + (1 - b) * p) := by rw [hpq, Real.rpow_one]
    _ = t ^ ((1 - a) * q) * t ^ ((1 - b) * p) := Real.rpow_add ht _ _
    _ ≤ _ := mul_le_mul h1 h2 (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg (by nlinarith) _)

lemma rpow_split (s p : ℝ) (hs : 0 < s) : s ^ (1 - p) * s ^ p = s := by
  rw [← Real.rpow_add hs]; simp

lemma caseI_lower (a b p s t X Y : ℝ) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : 0 ≤ 1 - p) (hs1 : 1 ≤ s) (h : s ≤ t) (hX : 1 ≤ X)
    (hXs : X = a + (1 - a) * s) (hYt : Y = b + (1 - b) * t) (hY : 1 ≤ Y) :
    X ^ (1 - p) * Y ^ p ≤ s ^ (1 - p) * (b * s + (1 - b) * t) ^ p := by
  have e1 : X ≤ s := by rw [hXs]; nlinarith
  have e2 : Y ≤ b * s + (1 - b) * t := by rw [hYt]; nlinarith
  exact mul_le_mul (Real.rpow_le_rpow (by linarith) e1 hp1)
    (Real.rpow_le_rpow (by linarith) e2 hp0) (Real.rpow_nonneg (by linarith) _)
    (Real.rpow_nonneg (by linarith) _)

lemma caseI_upper (a b p q s t X Y : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hp0 : 0 < p) (hq0 : 0 ≤ q) (hpq : (1 - a) * q + (1 - b) * p = 1)
    (hs1 : 1 ≤ s) (h : s ≤ t)
    (hXs : X = a + (1 - a) * s) (hYt : Y = b + (1 - b) * t) (hY : 1 ≤ Y) :
    s ^ (1 - p) * (b * s + (1 - b) * t) ^ p ≤ X ^ q * Y ^ p := by
  have hs0 : 0 < s := by linarith
  have hW0 : 0 ≤ b * s + (1 - b) * t := by nlinarith
  have hym0 : 0 < b + (1 - b) * s := by nlinarith
  have key1 : (b * s + (1 - b) * t) * (b + (1 - b) * s) ≤ Y * s := by
    have e : Y * s - (b * s + (1 - b) * t) * (b + (1 - b) * s)
        = b * (1 - b) * ((s - 1) * (t - s)) := by
      rw [hYt]; ring
    have : 0 ≤ b * (1 - b) * ((s - 1) * (t - s)) :=
      mul_nonneg (mul_nonneg hb0 (by linarith)) (mul_nonneg (by linarith) (by linarith))
    linarith
  have key2 : s ≤ X ^ q * (b + (1 - b) * s) ^ p := by
    rw [hXs]
    exact brk a b p q s ha0 ha1 hb0 hb1 hp0.le hq0 hpq hs0
  have key3 : s ^ (1 - p) * (b * s + (1 - b) * t) ^ p * (b + (1 - b) * s) ^ p
      ≤ X ^ q * Y ^ p * (b + (1 - b) * s) ^ p := by
    calc s ^ (1 - p) * (b * s + (1 - b) * t) ^ p * (b + (1 - b) * s) ^ p
        = s ^ (1 - p) * ((b * s + (1 - b) * t) * (b + (1 - b) * s)) ^ p := by
          rw [Real.mul_rpow hW0 hym0.le]; ring
      _ ≤ s ^ (1 - p) * (Y * s) ^ p := by
          gcongr
      _ = s * Y ^ p := by
          rw [Real.mul_rpow (by linarith) hs0.le,
            show s ^ (1 - p) * (Y ^ p * s ^ p) = (s ^ (1 - p) * s ^ p) * Y ^ p by ring,
            rpow_split s p hs0]
      _ ≤ X ^ q * (b + (1 - b) * s) ^ p * Y ^ p := by
          gcongr
      _ = X ^ q * Y ^ p * (b + (1 - b) * s) ^ p := by ring
  exact le_of_mul_le_mul_right key3 (Real.rpow_pos_of_pos hym0 _)

lemma caseII_upper (a b p q s t X Y : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hp0 : 0 ≤ p) (hq0 : 0 < q) (hpq : (1 - a) * q + (1 - b) * p = 1)
    (ht1 : 1 ≤ t) (h : t ≤ s)
    (hXs : X = a + (1 - a) * s) (hYt : Y = b + (1 - b) * t) (hX : 1 ≤ X) :
    t ^ (1 - q) * (a * t + (1 - a) * s) ^ q ≤ X ^ q * Y ^ p := by
  have ht0 : 0 < t := by linarith
  have hW0 : 0 ≤ a * t + (1 - a) * s := by nlinarith
  have hxm0 : 0 < a + (1 - a) * t := by nlinarith
  have key1 : (a * t + (1 - a) * s) * (a + (1 - a) * t) ≤ X * t := by
    have e : X * t - (a * t + (1 - a) * s) * (a + (1 - a) * t)
        = a * (1 - a) * ((t - 1) * (s - t)) := by
      rw [hXs]; ring
    have : 0 ≤ a * (1 - a) * ((t - 1) * (s - t)) :=
      mul_nonneg (mul_nonneg ha0 (by linarith)) (mul_nonneg (by linarith) (by linarith))
    linarith
  have key2 : t ≤ (a + (1 - a) * t) ^ q * Y ^ p := by
    rw [hYt]
    exact brk a b p q t ha0 ha1 hb0 hb1 hp0 hq0.le hpq ht0
  have key3 : t ^ (1 - q) * (a * t + (1 - a) * s) ^ q * (a + (1 - a) * t) ^ q
      ≤ X ^ q * Y ^ p * (a + (1 - a) * t) ^ q := by
    calc t ^ (1 - q) * (a * t + (1 - a) * s) ^ q * (a + (1 - a) * t) ^ q
        = t ^ (1 - q) * ((a * t + (1 - a) * s) * (a + (1 - a) * t)) ^ q := by
          rw [Real.mul_rpow hW0 hxm0.le]; ring
      _ ≤ t ^ (1 - q) * (X * t) ^ q := by
          gcongr
      _ = t * X ^ q := by
          rw [Real.mul_rpow (by linarith) ht0.le,
            show t ^ (1 - q) * (X ^ q * t ^ q) = (t ^ (1 - q) * t ^ q) * X ^ q by ring,
            rpow_split t q ht0]
      _ ≤ (a + (1 - a) * t) ^ q * Y ^ p * X ^ q := by
          gcongr
      _ = X ^ q * Y ^ p * (a + (1 - a) * t) ^ q := by ring
  exact le_of_mul_le_mul_right key3 (Real.rpow_pos_of_pos hxm0 _)

lemma caseII_lower (a b p q s t X Y : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : 0 ≤ 1 - p) (hq0 : 0 < q) (hq1 : 1 - p ≤ q * (1 - a))
    (ht1 : 1 ≤ t) (h : t ≤ s)
    (hXs : X = a + (1 - a) * s) (hYt : Y = b + (1 - b) * t) (hY : 1 ≤ Y) :
    X ^ (1 - p) * Y ^ p ≤ t ^ (1 - q) * (a * t + (1 - a) * s) ^ q := by
  have ht0 : 0 < t := by linarith
  have hxm1 : 1 ≤ a + (1 - a) * t := by nlinarith
  have hxm0 : 0 < a + (1 - a) * t := by linarith
  have hxmX : a + (1 - a) * t ≤ X := by rw [hXs]; nlinarith
  have hxmt : a + (1 - a) * t ≤ t := by nlinarith
  have hYt' : Y ≤ t := by rw [hYt]; nlinarith
  set xm := a + (1 - a) * t with hxm
  set lam := X / xm with hlam
  have hXlam : X = lam * xm := by rw [hlam]; field_simp
  have hlam1 : 1 ≤ lam := by rw [hlam, le_div_iff₀ hxm0]; linarith
  have hlam0 : 0 ≤ lam := by linarith
  set r := (1 - p) / q with hr
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have hr1 : r ≤ 1 - a := by
    rw [hr, div_le_iff₀ hq0]; linarith
  have hrq : r * q = 1 - p := by rw [hr]; field_simp
  have i1 : xm ^ (1 - p) * Y ^ p ≤ t := by
    calc xm ^ (1 - p) * Y ^ p ≤ t ^ (1 - p) * t ^ p := by
          apply mul_le_mul (Real.rpow_le_rpow hxm0.le hxmt hp1)
            (Real.rpow_le_rpow (by linarith) hYt' hp0) (Real.rpow_nonneg (by linarith) _)
            (Real.rpow_nonneg ht0.le _)
      _ = t := rpow_split t p ht0
  have i4 : lam ^ r ≤ r * lam + (1 - r) := by
    have := amgm (1 - r) lam (by linarith) (by linarith) hlam0
    rw [show (1 : ℝ) - (1 - r) = r by ring] at this
    linarith
  have i5 : lam ^ r * t ≤ a * t + (1 - a) * s := by
    have hWeq : a * t + (1 - a) * s = t + (lam - 1) * xm := by
      rw [show (lam - 1) * xm = lam * xm - xm by ring, ← hXlam, hXs, hxm]; ring
    have hrt : r * t ≤ xm := by
      have := mul_le_mul_of_nonneg_right hr1 ht0.le
      rw [hxm]; linarith
    have h2 : (lam - 1) * (r * t) ≤ (lam - 1) * xm :=
      mul_le_mul_of_nonneg_left hrt (sub_nonneg.mpr hlam1)
    have e : (r * lam + (1 - r)) * t = t + (lam - 1) * (r * t) := by ring
    calc lam ^ r * t ≤ (r * lam + (1 - r)) * t := mul_le_mul_of_nonneg_right i4 ht0.le
      _ ≤ _ := by rw [hWeq, e]; linarith
  calc X ^ (1 - p) * Y ^ p = lam ^ (1 - p) * (xm ^ (1 - p) * Y ^ p) := by
        rw [hXlam, Real.mul_rpow hlam0 hxm0.le]; ring
    _ ≤ lam ^ (1 - p) * t := by
        exact mul_le_mul_of_nonneg_left i1 (Real.rpow_nonneg hlam0 _)
    _ = t ^ (1 - q) * (lam ^ r * t) ^ q := by
        rw [Real.mul_rpow (Real.rpow_nonneg hlam0 _) ht0.le, ← Real.rpow_mul hlam0, hrq]
        rw [show t ^ (1 - q) * (lam ^ (1 - p) * t ^ q) = lam ^ (1 - p) * (t ^ (1 - q) * t ^ q)
          by ring, rpow_split t q ht0]
    _ ≤ t ^ (1 - q) * (a * t + (1 - a) * s) ^ q := by
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg ht0.le _)
        exact Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg hlam0 _) ht0.le) i5 hq0.le

lemma Phi_bounds (a b c p q X Y : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (habc : a + b + c = 1) (hp : p = a / ((1 - b) * (1 - c))) (hq : q = b / ((1 - c) * (1 - a)))
    (hX : 1 ≤ X) (hY : 1 ≤ Y) :
    X ^ (1 - p) * Y ^ p ≤ Phi a b p q X Y ∧ Phi a b p q X Y ≤ X ^ q * Y ^ p := by
  have ha1 : 0 < 1 - a := by linarith
  have hb1 : 0 < 1 - b := by linarith
  have hc1 : 0 < 1 - c := by linarith
  have hp0 : 0 < p := by rw [hp]; positivity
  have hq0 : 0 < q := by rw [hq]; positivity
  have hpb : p * (1 - b) = a / (1 - c) := by rw [hp]; field_simp
  have hqa : q * (1 - a) = b / (1 - c) := by rw [hq]; field_simp
  have hpq : (1 - a) * q + (1 - b) * p = 1 := by
    have : (1 - a) * q + (1 - b) * p = (a + b) / (1 - c) := by
      rw [mul_comm (1 - a), mul_comm (1 - b), hpb, hqa]; ring
    rw [this, div_eq_one_iff_eq hc1.ne']; linarith
  have h1p : 1 - p = b * c / ((1 - b) * (1 - c)) := by
    rw [hp]; field_simp; linarith
  have hp1 : 0 ≤ 1 - p := by rw [h1p]; positivity
  have hq1 : 1 - p ≤ q * (1 - a) := by
    rw [h1p, hqa, div_le_div_iff₀ (by positivity) hc1]
    have : c ≤ 1 - b := by linarith
    have := mul_le_mul_of_nonneg_left this hb.le
    have := mul_le_mul_of_nonneg_right this hc1.le
    nlinarith
  have hXs : X = a + (1 - a) * ((X - a) / (1 - a)) := by field_simp; ring
  have hYt : Y = b + (1 - b) * ((Y - b) / (1 - b)) := by field_simp; ring
  have hs1 : 1 ≤ (X - a) / (1 - a) := by rw [le_div_iff₀ ha1]; linarith
  have ht1 : 1 ≤ (Y - b) / (1 - b) := by rw [le_div_iff₀ hb1]; linarith
  unfold Phi
  split_ifs with h
  · exact ⟨caseI_lower a b p _ _ X Y ha.le hb.le (by linarith) hp0.le hp1 hs1 h hX hXs hYt hY,
      caseI_upper a b p q _ _ X Y ha.le (by linarith) hb.le (by linarith) hp0 hq0.le hpq hs1 h
        hXs hYt hY⟩
  · have h' := (lt_of_not_ge h).le
    exact ⟨caseII_lower a b p q _ _ X Y ha.le (by linarith) hb.le (by linarith) hp0.le hp1 hq0
        hq1 ht1 h' hXs hYt hY,
      caseII_upper a b p q _ _ X Y ha.le (by linarith) hb.le (by linarith) hp0.le hq0 hpq ht1 h'
        hXs hYt hX⟩

end P2M_36376ca5

open P2M_36376ca5 in
theorem solution (θ : Fin 3 → ℝ) (hθ : InTheta θ) (x y z : ℕ) (hx : 1 ≤ x)
    (hy : 1 ≤ y) (hz : z = x + y - 1) :
    (x : ℝ) ^ (1 - pExp θ 0) * (y : ℝ) ^ pExp θ 0 ≤ FstarTriple θ ![(x : ℝ), (y : ℝ), (z : ℝ)] ∧
      FstarTriple θ ![(x : ℝ), (y : ℝ), (z : ℝ)] ≤ (x : ℝ) ^ pExp θ 1 * (y : ℝ) ^ pExp θ 0 := by
  have hzR : (z : ℝ) = (x : ℝ) + y - 1 := by
    subst hz; rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hx' : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hy' : (1 : ℝ) ≤ y := by exact_mod_cast hy
  rw [hzR, F_eq θ hθ _ _ hx' hy']
  exact Phi_bounds (θ 0) (θ 1) (θ 2) (pExp θ 0) (pExp θ 1) _ _ (hθ.1 0) (hθ.1 1) (hθ.1 2) hθ.2
    rfl rfl hx' hy'
