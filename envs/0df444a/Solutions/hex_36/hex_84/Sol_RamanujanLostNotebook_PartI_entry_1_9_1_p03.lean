-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_1_9_1_p03
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-11T01:47:06.952013+00:00
-- url     : https://prove2.me/submissions/caaeee05-b342-495e-b2b9-bb0ea7e14be1

import Definitions.hex_46.hex_5b.Def_RamanujanLostNotebook_PartI_ch01_ch1R
import Definitions.hex_e0.hex_07.Def_RamanujanLostNotebook_PartI_ch01_ch1SquareRoot
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_18.hex_45.Def_RamanujanLostNotebook_PartI_shared_ramanujanTheta
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi
import Definitions.hex_c1.hex_88.Def_RNotes_P2M_PartI_entry_1_9_1_core_aux
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_1_9_1_p03`

Title: U1, V1 dissection component 3.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Entry 1.9.1, p. 39, eq. (1.9.3).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    ((((-2) * (Complex.exp (((Real.log q : ℂ) / 5)))) * (ramanujanTheta ((-((q : ℂ) ^ 3))) ((-((q : ℂ) ^ 7))))) / (thetaPhi ((-((q : ℂ) ^ 5))))) = (((((((thetaPhi ((-(q : ℂ)))) / (thetaPhi ((-((q : ℂ) ^ 5))))) ^ 2) + 1) - (ch1SquareRoot ((((((thetaPhi ((-(q : ℂ)))) / (thetaPhi ((-((q : ℂ) ^ 5))))) ^ 4) - (2 * (((thetaPhi ((-(q : ℂ)))) / (thetaPhi ((-((q : ℂ) ^ 5))))) ^ 2))) + 5)))) / 2) / ((ch1R ((2 * (Real.log q : ℂ)))) ^ 2)) := by
  have hUc := e191c_U_cast q h0 h1
  have hR2 := e191c_R2_bridge q h0 h1
  have hA := e191c_A_cast q h0 h1
  have hL7 := e191c_L7 q h0 h1
  have hL9 := e191c_L9 q h0 h1
  have hE1 := e191c_E1 q h0 h1
  have hu0 : RNotes.PartI.Chapter02.R q ≠ 0 :=
    ne_of_gt (RNotes.PartI.Chapter02.T1RRAnalytic.R_pos q h0 h1)
  have hv0 : RNotes.PartI.Chapter02.R (q^2) ≠ 0 :=
    ne_of_gt (RNotes.PartI.Chapter02.T1RRAnalytic.R_pos (q^2) (pow_pos h0 _)
      (pow_lt_one₀ h0.le h1 (by norm_num)))
  have hk1 : 1 - RNotes.PartI.Chapter02.T1RRAnalytic.k q ≠ 0 := by
    have := RNotes.PartI.Chapter02.T1RRAnalytic.k_lt_one q h0 h1; linarith
  have hk2ne : 1 - (RNotes.PartI.Chapter02.T1RRAnalytic.k q)^2 ≠ 0 := by
    have hk0 := RNotes.PartI.Chapter02.T1RRAnalytic.k_pos q h0 h1
    have hk1' := RNotes.PartI.Chapter02.T1RRAnalytic.k_lt_one q h0 h1
    nlinarith [sq_nonneg (RNotes.PartI.Chapter02.T1RRAnalytic.k q)]
  have hDnonneg : 0 ≤ (RNotes.PartI.Chapter02.Entry_2_5_1.s1 q)^4 -
      2 * (RNotes.PartI.Chapter02.Entry_2_5_1.s1 q)^2 + 5 := by
    nlinarith [sq_nonneg ((RNotes.PartI.Chapter02.Entry_2_5_1.s1 q)^2 - 1)]
  have hS1 : ((RNotes.PartI.Chapter02.Entry_2_5_1.s1 q)^2 + 1 -
      Real.sqrt ((RNotes.PartI.Chapter02.Entry_2_5_1.s1 q)^4 -
        2 * (RNotes.PartI.Chapter02.Entry_2_5_1.s1 q)^2 + 5)) / 2 =
      -2 * RNotes.PartI.Chapter02.T1RRAnalytic.k q /
        (1 - RNotes.PartI.Chapter02.T1RRAnalytic.k q) := by
    rw [hL9, hE1]
    field_simp [hk1, hk2ne]
    ring
  have hreal : (RNotes.PartI.Chapter02.Entry_2_5_1.s1 q - 1) /
      RNotes.PartI.Chapter02.R (q^4) =
      (((RNotes.PartI.Chapter02.Entry_2_5_1.s1 q)^2 + 1 -
        Real.sqrt ((RNotes.PartI.Chapter02.Entry_2_5_1.s1 q)^4 -
          2 * (RNotes.PartI.Chapter02.Entry_2_5_1.s1 q)^2 + 5)) / 2) /
        RNotes.PartI.Chapter02.R (q^2)^2 := by
    rw [hL7, hS1]
    have hkdef : RNotes.PartI.Chapter02.T1RRAnalytic.k q =
        RNotes.PartI.Chapter02.R q * RNotes.PartI.Chapter02.R (q^2)^2 := rfl
    have hk1' : 1 - RNotes.PartI.Chapter02.R q *
        RNotes.PartI.Chapter02.R (q^2)^2 ≠ 0 := by
      rw [← hkdef]; exact hk1
    rw [hkdef]
    field_simp [hu0, hv0, hk1']
  rw [← hUc, hR2, ← hA, e191c_sqrt_poly _ hDnonneg]
  push_cast
  exact_mod_cast hreal
