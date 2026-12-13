-- Prove2me | solution 1 for RefractedLevy2010.Bridges.antitoneIncrementsLipschitz
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:12:04.200074+00:00
-- url     : https://prove2.me/submissions/6ae4de70-92c2-461d-9fa5-ab75a59b4fbd

import Mathlib

open Set MeasureTheory

theorem solution (g : ℝ → ℝ) (hmon : MonotoneOn g (Ici (0 : ℝ)))
    (hdec : ∀ x y h : ℝ, 0 ≤ x → x ≤ y → 0 ≤ h → g (y+h)-g y ≤ g (x+h)-g x)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      |g x-g y| ≤ (2*(g b-g 0)/a) * |x-y| := by
  have hb0 := ha.le.trans hab
  have hgg : 0 ≤ g b-g 0 := sub_nonneg.mpr (hmon (mem_Ici.mpr le_rfl) (mem_Ici.mpr hb0) hb0)
  have hc : 0 ≤ 2*(g b-g 0)/a := by positivity
  suffices H : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
        g y-g x ≤ (2*(g b-g 0)/a)*(y-x) by
    intro x hx y hy
    rcases le_total x y with h|h
    · have hg := hmon (mem_Ici.mpr (ha.le.trans hx.1)) (mem_Ici.mpr (ha.le.trans hy.1)) h
      rw [abs_of_nonpos (sub_nonpos.mpr hg),abs_of_nonpos (sub_nonpos.mpr h),neg_sub,neg_sub]
      exact H x hx y hy h
    · have hg := hmon (mem_Ici.mpr (ha.le.trans hy.1)) (mem_Ici.mpr (ha.le.trans hx.1)) h
      rw [abs_of_nonneg (sub_nonneg.mpr hg),abs_of_nonneg (sub_nonneg.mpr h)]
      exact H y hy x hx h
  intro x hx y hy hxy
  have hx0 : 0 ≤ x := ha.le.trans hx.1
  have hy0 : 0 ≤ y := ha.le.trans hy.1
  have hbound : g y-g x ≤ g b-g 0 := by
    have hgb := hmon (mem_Ici.mpr hy0) (mem_Ici.mpr hb0) hy.2
    have hg0 := hmon (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx0) hx0
    linarith
  by_cases he : x = y
  · simp [he]
  let h := y-x
  have hh : 0 < h := sub_pos.mpr (lt_of_le_of_ne hxy he)
  by_cases hlarge : a/2 ≤ h
  · have H : g b-g 0 ≤ (2*(g b-g 0)/a) * h := by
      calc
        g b-g 0 = (2*(g b-g 0)/a)*(a/2) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hlarge hc
    exact hbound.trans H
  · let n := ⌊a/h⌋₊
    have hnd : (n : ℝ) ≤ a/h := Nat.floor_le (div_nonneg ha.le hh.le)
    have hnA : (n : ℝ)*h ≤ a := (le_div_iff₀ hh).mp hnd
    have hnB : a/h < (n : ℝ)+1 := Nat.lt_floor_add_one _
    have hnC : a < (n : ℝ)*h + h := by
      have H := (div_lt_iff₀ hh).mp hnB
      linarith [H]
    have hnPos : 0 < (n : ℝ)*h := by linarith [lt_of_not_ge hlarge]
    have hnH : a/2 ≤ (n : ℝ)*h := by linarith [lt_of_not_ge hlarge]
    have hTel (k : ℕ) (hk : k ≤ n) : (k : ℝ)*(g y-g x) ≤ g ((k : ℝ)*h)-g 0 := by
      induction k with
      | zero => simp
      | succ k ih =>
        have hk' : k ≤ n := (Nat.le_succ k).trans hk
        have hkh : (k : ℝ)*h ≤ x := ((mul_le_mul_of_nonneg_right
          (by exact_mod_cast hk' : (k : ℝ) ≤ n) hh.le).trans hnA).trans hx.1
        have hI := hdec ((k : ℝ)*h) x h (by positivity) hkh hh.le
        have hE : x+h = y := by dsimp [h]; ring
        rw [hE,← add_one_mul,← Nat.cast_succ] at hI
        push_cast at hI ⊢
        linarith [ih hk']
    have hTel' := hTel n le_rfl
    have hGb := hmon (mem_Ici.mpr (by positivity : 0 ≤ (n : ℝ)*h)) (mem_Ici.mpr hb0) (hnA.trans hab)
    have hDiv : g y-g x ≤ (g b-g 0)/(n : ℝ) := by
      apply (le_div_iff₀ (pos_of_mul_pos_left hnPos hh.le)).2
      linarith [hTel',hGb,mul_comm (g y-g x) (n : ℝ)]
    have hInv : (g b-g 0)/(n : ℝ) ≤ (2*(g b-g 0)/a) * h := by
      apply (div_le_iff₀ (pos_of_mul_pos_left hnPos hh.le)).2
      have H := mul_le_mul_of_nonneg_left hnH hc
      calc
        g b-g 0 = (2*(g b-g 0)/a)*(a/2) := by field_simp
        _ ≤ _ := H.trans_eq (by ring)
    exact hDiv.trans hInv
