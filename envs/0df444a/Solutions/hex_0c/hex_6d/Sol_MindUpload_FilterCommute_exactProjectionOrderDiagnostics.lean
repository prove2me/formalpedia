-- Prove2me | solution 1 for MindUpload.FilterCommute.exactProjectionOrderDiagnostics
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-09T18:35:43.949044+00:00
-- url     : https://prove2.me/submissions/927cc20f-4504-4118-910d-93ccbf48cc24

import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace FilterCommuteAux11

def dotAux11 (c s : ℚ) (x : ℚ × ℚ) : ℚ := c*x.1+s*x.2

def cutAAux11 (x : ℚ × ℚ) : ℚ × ℚ := (0,x.2)

def cutBAux11 (c s : ℚ) (x : ℚ × ℚ) : ℚ × ℚ :=
  (x.1-c*dotAux11 c s x,x.2-s*dotAux11 c s x)

def energyAux11 (x : ℚ × ℚ) : ℚ := x.1^2+x.2^2

def gapAux11 (c s : ℚ) (x : ℚ × ℚ) : ℚ :=
  energyAux11 (cutBAux11 c s (cutAAux11 x)) - energyAux11 (cutAAux11 (cutBAux11 c s x))

def discrepancyAux11 (c s : ℚ) (x : ℚ × ℚ) : ℚ :=
  let y := cutBAux11 c s (cutAAux11 x)
  let z := cutAAux11 (cutBAux11 c s x)
  energyAux11 (y.1-z.1,y.2-z.2)

private lemma gapEqAux11 (c s : ℚ) (h : c^2+s^2=1) (x : ℚ × ℚ) :
    gapAux11 c s x = c^2*((dotAux11 c s x)^2 - x.1^2) := by
  obtain ⟨p, q⟩ := x
  simp only [gapAux11, cutAAux11, cutBAux11, energyAux11, dotAux11]
  linear_combination (s^2*q^2-(c*p+s*q)^2) * h

private lemma discEqAux11 (c s : ℚ) (h : c^2+s^2=1) (x : ℚ × ℚ) :
    discrepancyAux11 c s x = c^2*(x.1^2+(dotAux11 c s x)^2-2*c*x.1*(dotAux11 c s x)) := by
  obtain ⟨p, q⟩ := x
  simp only [discrepancyAux11, cutAAux11, cutBAux11, energyAux11, dotAux11]
  linear_combination (c^2*p^2) * h

end FilterCommuteAux11

open FilterCommuteAux11

theorem solution (c s a b G H : ℚ) (h : c^2+s^2=1)
    (hs : s ≠ 0) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∃ x : ℚ × ℚ, |x.1|=a ∧ |dotAux11 c s x|=b ∧
      gapAux11 c s x=G ∧ discrepancyAux11 c s x=H) ↔
    G=c^2*(b^2-a^2) ∧
    (H=c^2*(a^2+b^2-2*c*a*b) ∨ H=c^2*(a^2+b^2+2*c*a*b)) := by
  have key : ∀ p d : ℚ, ∃ x : ℚ × ℚ, x.1 = p ∧ dotAux11 c s x = d := by
    intro p d
    refine ⟨(p, (d - c*p)/s), rfl, ?_⟩
    simp only [dotAux11]
    field_simp
    ring
  constructor
  · rintro ⟨⟨p, q⟩, hp, hd, hG, hH⟩
    have hp2 : p^2 = a^2 := by
      rw [← hp]
      exact (sq_abs p).symm
    have hd2 : (c*p+s*q)^2 = b^2 := by
      have h1 : (dotAux11 c s (p, q))^2 = b^2 := by
        rw [← hd]
        exact (sq_abs _).symm
      simpa [dotAux11] using h1
    have hGeq : G = c^2*(b^2-a^2) := by
      have hg := gapEqAux11 c s h (p, q)
      simp only [dotAux11] at hg
      rw [← hG, hg, hd2, hp2]
    have hHeq : H = c^2*(a^2+b^2-2*c*p*(c*p+s*q)) := by
      have hdd := discEqAux11 c s h (p, q)
      simp only [dotAux11] at hdd
      rw [← hH, hdd, hp2, hd2]
    have hprod : (p*(c*p+s*q))^2 = (a*b)^2 := by
      rw [mul_pow, hp2, hd2]
      ring
    have hfactor : (p*(c*p+s*q) - a*b)*(p*(c*p+s*q) + a*b) = 0 := by
      have hexp : (p*(c*p+s*q) - a*b)*(p*(c*p+s*q) + a*b)
          = (p*(c*p+s*q))^2 - (a*b)^2 := by ring
      rw [hexp, hprod, sub_self]
    refine ⟨hGeq, ?_⟩
    rcases mul_eq_zero.1 hfactor with hpd | hpd
    · left
      have hpd' : p*(c*p+s*q) = a*b := by linarith [hpd]
      linear_combination hHeq - 2*c^3*hpd'
    · right
      have hpd' : p*(c*p+s*q) = -(a*b) := by linarith [hpd]
      linear_combination hHeq - 2*c^3*hpd'
  · rintro ⟨hG, hH⟩
    rcases hH with hH | hH
    · obtain ⟨x, hx1, hxd⟩ := key a b
      refine ⟨x, ?_, ?_, ?_, ?_⟩
      · rw [hx1]
        exact abs_of_nonneg ha
      · rw [hxd]
        exact abs_of_nonneg hb
      · rw [gapEqAux11 c s h x, hx1, hxd, ← hG]
      · rw [discEqAux11 c s h x, hx1, hxd, ← hH]
    · obtain ⟨x, hx1, hxd⟩ := key a (-b)
      refine ⟨x, ?_, ?_, ?_, ?_⟩
      · rw [hx1]
        exact abs_of_nonneg ha
      · rw [hxd, abs_neg]
        exact abs_of_nonneg hb
      · rw [gapEqAux11 c s h x, hx1, hxd, hG]
        ring
      · rw [discEqAux11 c s h x, hx1, hxd, hH]
        ring
