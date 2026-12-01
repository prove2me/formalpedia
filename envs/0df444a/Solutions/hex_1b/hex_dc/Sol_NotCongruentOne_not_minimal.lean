-- Prove2me | solution 1 for NotCongruentOne.not_minimal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:05:25.73763+00:00
-- url     : https://prove2.me/submissions/6362707b-de81-41e4-a49d-0e551b05cfd2

import Mathlib
import Definitions.hex_67.hex_65.Def_BSDNotCongruentOne
import Theorems.hex_91.hex_06.Thm_NotCongruentOne_Sol_x_ne_zero
import Theorems.hex_e8.hex_23.Thm_NotCongruentOne_coprime_xy
import Theorems.hex_82.hex_c6.Thm_NotCongruentOne_coprime_yz
import Theorems.hex_ca.hex_7d.Thm_NotCongruentOne_descenso_par

set_option autoImplicit true
open NotCongruentOne
namespace NotCongruentOne
theorem _root_.solution {x y z : ℤ} (h : Minimal x y z) : False := by
  -- work with |x|, |y|, |z|: the same equation and the same measure
  set X : ℤ := (x.natAbs : ℤ) with hX
  set Y : ℤ := (y.natAbs : ℤ) with hY
  set Z : ℤ := (z.natAbs : ℤ) with hZ
  have hX2 : X ^ 2 = x ^ 2 := Int.natAbs_sq x
  have hY2 : Y ^ 2 = y ^ 2 := Int.natAbs_sq y
  have hZ2 : Z ^ 2 = z ^ 2 := Int.natAbs_sq z
  have hx0 : x ≠ 0 := h.1.x_ne_zero
  have hXp : 0 < X := Int.natCast_pos.mpr (Int.natAbs_pos.mpr hx0)
  have hYp : 0 < Y := Int.natCast_pos.mpr (Int.natAbs_pos.mpr h.1.1)
  have hZp : 0 < Z := Int.natCast_pos.mpr (Int.natAbs_pos.mpr h.1.2.1)
  have heq : X ^ 4 - Y ^ 4 = Z ^ 2 := by
    have := h.1.2.2
    calc X ^ 4 - Y ^ 4 = (X ^ 2) ^ 2 - (Y ^ 2) ^ 2 := by ring
      _ = (x ^ 2) ^ 2 - (y ^ 2) ^ 2 := by rw [hX2, hY2]
      _ = z ^ 2 := by linear_combination this
      _ = Z ^ 2 := hZ2.symm
  have hcxy : Int.gcd X Y = 1 := by
    have := coprime_xy h
    simpa [X, Y, Int.gcd, Int.natAbs_abs] using this
  have hcyz : Int.gcd Y Z = 1 := by
    have := coprime_yz h
    simpa [Y, Z, Int.gcd, Int.natAbs_abs] using this
  have hXabs : X.natAbs = x.natAbs := by simp [X, Int.natAbs_abs]
  -- any smaller solution contradicts minimality
  have menor : ∀ u v q, Sol u v q → u.natAbs < X.natAbs → False := by
    intro u v q hs hlt
    have := h.2 u v q hs
    omega
  rcases Int.emod_two_eq_zero_or_one Y with hYe | hYo
  · -- y even: then z is odd
    have hZo : Z % 2 = 1 := by
      rcases Int.emod_two_eq_zero_or_one Z with hZe | hZo
      · exfalso
        have h2 : (2 : ℤ) ∣ (Int.gcd Y Z : ℤ) :=
          Int.dvd_coe_gcd (Int.dvd_of_emod_eq_zero hYe) (Int.dvd_of_emod_eq_zero hZe)
        rw [hcyz] at h2
        revert h2; decide
      · exact hZo
    have ht : PythagoreanTriple Z (Y ^ 2) (X ^ 2) := by
      delta PythagoreanTriple
      linear_combination -heq
    have hg : Int.gcd Z (Y ^ 2) = 1 := by
      rw [Int.gcd_comm]
      exact Int.isCoprime_iff_gcd_eq_one.mp (Int.isCoprime_iff_gcd_eq_one.mpr hcyz).pow_left
    obtain ⟨m, n, h1, h2, h3, h4, h5, h6⟩ := ht.coprime_classification' hg hZo (by positivity)
    have hm : 0 < m := by
      rcases h6.lt_or_eq with h6 | h6
      · exact h6
      · subst h6; have : 0 < Y ^ 2 := by positivity
        simp at h2; linarith
    have hn : 0 < n := by
      have : 0 < Y ^ 2 := by positivity
      rcases le_or_gt n 0 with hn | hn
      · have : 2 * m * n ≤ 0 := by nlinarith
        linarith
      · exact hn
    rcases h5 with ⟨hme, hno⟩ | ⟨hmo, hne⟩
    · obtain ⟨u, v, q, hs, hlt⟩ := descenso_par hn hm hXp hno hme
        (by rw [Int.gcd_comm]; exact h4) (show X ^ 2 = n ^ 2 + m ^ 2 by rw [h3]; ring)
        (show Y ^ 2 = 2 * n * m by rw [h2]; ring)
      exact menor u v q hs hlt
    · obtain ⟨u, v, q, hs, hlt⟩ := descenso_par hm hn hXp hmo hne h4 h3 h2
      exact menor u v q hs hlt
  · -- y odd
    have ht : PythagoreanTriple (Y ^ 2) Z (X ^ 2) := by
      delta PythagoreanTriple
      linear_combination -heq
    have hg : Int.gcd (Y ^ 2) Z = 1 :=
      Int.isCoprime_iff_gcd_eq_one.mp (Int.isCoprime_iff_gcd_eq_one.mpr hcyz).pow_left
    have hY22 : Y ^ 2 % 2 = 1 := by rw [sq, Int.mul_emod, hYo]; decide
    obtain ⟨m, n, h1, h2, h3, h4, -, -⟩ := ht.coprime_classification' hg hY22 (by positivity)
    have hn0 : n ≠ 0 := by rintro rfl; simp at h2; linarith
    refine menor m n (X * Y) ⟨hn0, by positivity, ?_⟩ ?_
    · have : X ^ 2 * Y ^ 2 = (m ^ 2 + n ^ 2) * (m ^ 2 - n ^ 2) := by rw [h3, h1]
      linear_combination -this
    · rw [Int.natAbs_lt_iff_sq_lt, h3]
      have : 0 < n ^ 2 := by positivity
      linarith
end NotCongruentOne
