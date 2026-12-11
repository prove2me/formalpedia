-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_1_9_1_p09
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-11T01:47:17.226395+00:00
-- url     : https://prove2.me/submissions/0f4b417c-ee00-4ae8-afca-ed99ec01f57f

import Definitions.hex_18.hex_45.Def_RamanujanLostNotebook_PartI_shared_ramanujanTheta
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi
import Definitions.hex_c1.hex_88.Def_RNotes_P2M_PartI_entry_1_9_1_core_aux
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_1_9_1_p09`

Title: U1, V1 dissection component 9.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Entry 1.9.1, p. 40, eq. (1.9.8).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    ((((((-2) * (Complex.exp (((Real.log q : ℂ) / 5)))) * (ramanujanTheta ((-((q : ℂ) ^ 3))) ((-((q : ℂ) ^ 7))))) / (thetaPhi ((-((q : ℂ) ^ 5))))) ^ 5) + ((((2 * ((Complex.exp (((Real.log q : ℂ) / 5))) ^ 4)) * (ramanujanTheta ((-(q : ℂ))) ((-((q : ℂ) ^ 9))))) / (thetaPhi ((-((q : ℂ) ^ 5))))) ^ 5)) = (((((((thetaPhi ((-(q : ℂ)))) / (thetaPhi ((-((q : ℂ) ^ 5))))) ^ 2) - 1) ^ 3) - ((2 * (((thetaPhi ((-(q : ℂ)))) / (thetaPhi ((-((q : ℂ) ^ 5))))) ^
        2)) * ((((thetaPhi ((-(q : ℂ)))) / (thetaPhi ((-((q : ℂ) ^ 5))))) ^ 2) - 1))) + (10 * ((((thetaPhi ((-(q : ℂ)))) / (thetaPhi ((-((q : ℂ) ^ 5))))) ^ 2) - 1))) := by
  have hUc := e191c_U_cast q h0 h1
  have hVc := e191c_V_cast q h0 h1
  have hA := e191c_A_cast q h0 h1
  have hL7 := e191c_L7 q h0 h1
  have hL8 := e191c_L8 q h0 h1
  have hE1 := e191c_E1 q h0 h1
  have hreal : ((RNotes.PartI.Chapter02.Entry_2_5_1.s1 q - 1) /
      RNotes.PartI.Chapter02.R (q^4))^5 +
      ((1 + RNotes.PartI.Chapter02.Entry_2_5_1.s1 q) *
        RNotes.PartI.Chapter02.R (q^4))^5 =
      (((RNotes.PartI.Chapter02.Entry_2_5_1.s1 q)^2 - 1)^3 -
        2 * (RNotes.PartI.Chapter02.Entry_2_5_1.s1 q)^2 *
          ((RNotes.PartI.Chapter02.Entry_2_5_1.s1 q)^2 - 1)) +
        10 * ((RNotes.PartI.Chapter02.Entry_2_5_1.s1 q)^2 - 1) := by
    obtain ⟨hk0, hk1lt, hu5eq, _⟩ :=
      RNotes.PartI.Chapter02.T1RRAnalytic.k_parameterization q h0 h1
    set u : ℝ := RNotes.PartI.Chapter02.R q with hu
    set k : ℝ := RNotes.PartI.Chapter02.T1RRAnalytic.k q with hk
    have hu0 : u ≠ 0 := by
      rw [hu]; exact ne_of_gt (RNotes.PartI.Chapter02.T1RRAnalytic.R_pos q h0 h1)
    have hk1 : 1 - k ≠ 0 := by
      rw [hk]; have := RNotes.PartI.Chapter02.T1RRAnalytic.k_lt_one q h0 h1; linarith
    have hk1p : 1 + k ≠ 0 := by
      rw [hk]; have := RNotes.PartI.Chapter02.T1RRAnalytic.k_pos q h0 h1; linarith
    have hk2 : 1 - k^2 ≠ 0 := by
      rw [hk]
      have hk0' := RNotes.PartI.Chapter02.T1RRAnalytic.k_pos q h0 h1
      have hk1' := RNotes.PartI.Chapter02.T1RRAnalytic.k_lt_one q h0 h1
      nlinarith [sq_nonneg (RNotes.PartI.Chapter02.T1RRAnalytic.k q)]
    have hk0' : k ≠ 0 := by rw [hk]; exact ne_of_gt hk0
    have hr : (1 - k) / (1 + k) ≠ 0 := div_ne_zero hk1 hk1p
    have hu5 : u^5 = k * ((1 - k) / (1 + k))^2 := by
      rw [hu, hk]; exact hu5eq
    have hkey : (-2*u/(1-k))^5 + (2*k/((1+k)*u))^5 =
        (((1-4*k-k^2)/(1-k^2) - 1)^3 -
          2*((1-4*k-k^2)/(1-k^2))*((1-4*k-k^2)/(1-k^2)-1) +
          10*((1-4*k-k^2)/(1-k^2)-1)) := by
      rw [show (-2*u/(1-k))^5 = -32*u^5/(1-k)^5 from by
        field_simp [hk1] <;> ring]
      rw [show (2*k/((1+k)*u))^5 = 32*k^5/((1+k)^5*u^5) from by
        field_simp [hk1p, hu0] <;> ring]
      rw [hu5]
      field_simp [hk0', hr, hk1, hk1p, hk2]
      ring
    rw [hL7, hL8, hE1]
    exact hkey
  rw [← hUc, ← hVc, ← hA]
  push_cast
  exact_mod_cast hreal
