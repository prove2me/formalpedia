-- Prove2me | Definitions.hex_f6.hex_25.Def_RNotes_P2M_PartI_entry_1_9_1_p07_aux
-- name    : RNotes_P2M_PartI_entry_1_9_1_p07_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-11T15:39:30.721037+00:00
-- url     : https://prove2.me/theorems/f625e87f-105f-5295-824d-db9f82a111ff
-- title:
--   Lost Notebook formalization support module P2M.PartI.entry_1_9_1_p07_aux
-- statement:
--   Support module `RNotes.P2M.PartI.entry_1_9_1_p07_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 6 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.entry_1_9_1_p07_aux of the rnote repository at latest.

import Definitions.hex_e0.hex_07.Def_RamanujanLostNotebook_PartI_ch01_ch1SquareRoot
import Definitions.hex_40.hex_0a.Def_RNotes_P2M_PartI_entry_1_9_1_p02_aux
import Definitions.hex_52.hex_b2.Def_RNotes_P2M_PartI_entry_1_7_1_p03_aux
import Definitions.hex_84.hex_45.Def_RNotes_P2M_PartI_entry_1_8_2_p01
import Definitions.hex_d3.hex_a5.Def_RNotes_P2M_PartI_entry_1_9_1_p08
import Definitions.hex_c1.hex_88.Def_RNotes_P2M_PartI_entry_1_9_1_core_aux
import Definitions.hex_a9.hex_64.Def_RNotes_PartII_Chapter01_Entry_1_7_13
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
Helper lemmas for `entry_1_9_1_p07`. No node header.
-/
namespace RamanujanLostNotebook.PartI

/-- Root selection for the real quadratic. -/
theorem e197_root (A x : ℝ) (hA : A ^ 2 ≤ 1) (hx : x < 2)
    (hq : x ^ 2 + (A ^ 2 - 3) * x - (A ^ 2 - 1) = 0) :
    x = (-(A ^ 2 - 3) - Real.sqrt (A ^ 4 - 2 * A ^ 2 + 5)) / 2 := by
  have hD : 0 ≤ A ^ 4 - 2 * A ^ 2 + 5 := by nlinarith [sq_nonneg (A ^ 2 - 1)]
  have hs2 := Real.sq_sqrt hD
  have hs0 := Real.sqrt_nonneg (A ^ 4 - 2 * A ^ 2 + 5)
  have hs4 : 2 ≤ Real.sqrt (A ^ 4 - 2 * A ^ 2 + 5) := by
    nlinarith [sq_nonneg (A ^ 2 - 1)]
  have hfac : (2 * x + A ^ 2 - 3 - Real.sqrt (A ^ 4 - 2 * A ^ 2 + 5)) *
      (2 * x + A ^ 2 - 3 + Real.sqrt (A ^ 4 - 2 * A ^ 2 + 5)) = 0 := by
    linear_combination 4 * hq - hs2
  rcases mul_eq_zero.1 hfac with h | h
  · exfalso; linarith
  · linarith

/-- `ch1SquareRoot` agrees with `Real.sqrt` on nonnegative reals. -/
theorem e197_sqrt (r : ℝ) (hr : 0 ≤ r) :
    ch1SquareRoot (r : ℂ) = ((Real.sqrt r : ℝ) : ℂ) := by
  unfold ch1SquareRoot
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hr]
  congr 1
  push_cast
  ring

/-- The new theta identity (diamond):
`a / R - L * R = A^2 - 3`, where `a` is the left side of `entry_1_9_1_p02`,
`L` the left side of `entry_1_9_1_p07`, and `A = thetaPhi (-q)/thetaPhi (-q^5)`. -/
theorem e197_diamond (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    (((-2) * Complex.exp ((Real.log q : ℂ) / 5)) *
        ramanujanTheta (-((q:ℂ)^3)) (-((q:ℂ)^7)) / thetaPhi (-((q:ℂ)^5)))
        / ch1R (Real.log q : ℂ)
      - (2 * Complex.exp ((Real.log q : ℂ) / 5) ^ 4 *
          ramanujanTheta (-(q:ℂ)) (-((q:ℂ)^9)) / thetaPhi (-((q:ℂ)^5)))
        * ch1R (Real.log q : ℂ)
      = (thetaPhi (-(q:ℂ)) / thetaPhi (-((q:ℂ)^5))) ^ 2 - 3 := by
  have hUc := e191c_U_cast q h0 h1
  have hVc := e191c_V_cast q h0 h1
  have hR := e182_R_bridge q h0 h1
  have hA := e191c_A_cast q h0 h1
  have hL7 := e191c_L7 q h0 h1
  have hL8 := e191c_L8 q h0 h1
  have hE1 := e191c_E1 q h0 h1
  have hreal : (RNotes.PartI.Chapter02.Entry_2_5_1.s1 q - 1) /
      RNotes.PartI.Chapter02.R (q^4) / RNotes.PartI.Chapter02.R q -
      ((1 + RNotes.PartI.Chapter02.Entry_2_5_1.s1 q) *
        RNotes.PartI.Chapter02.R (q^4)) * RNotes.PartI.Chapter02.R q =
      (RNotes.PartI.Chapter02.Entry_2_5_1.s1 q)^2 - 3 := by
    have hu0 : RNotes.PartI.Chapter02.R q ≠ 0 :=
      ne_of_gt (RNotes.PartI.Chapter02.T1RRAnalytic.R_pos q h0 h1)
    have hk1 : 1 - RNotes.PartI.Chapter02.T1RRAnalytic.k q ≠ 0 := by
      have := RNotes.PartI.Chapter02.T1RRAnalytic.k_lt_one q h0 h1; linarith
    have hk1p : 1 + RNotes.PartI.Chapter02.T1RRAnalytic.k q ≠ 0 := by
      have := RNotes.PartI.Chapter02.T1RRAnalytic.k_pos q h0 h1; positivity
    have hk2ne : 1 - (RNotes.PartI.Chapter02.T1RRAnalytic.k q)^2 ≠ 0 := by
      have hk0 := RNotes.PartI.Chapter02.T1RRAnalytic.k_pos q h0 h1
      have hk1' := RNotes.PartI.Chapter02.T1RRAnalytic.k_lt_one q h0 h1
      nlinarith [sq_nonneg (RNotes.PartI.Chapter02.T1RRAnalytic.k q)]
    rw [hL7, hL8, hE1]
    field_simp [hu0, hk1, hk1p, hk2ne]
    ring
  rw [← hUc, ← hVc, hR, ← hA]
  push_cast
  exact_mod_cast hreal

/-- `A = thetaPhi (-q)/thetaPhi (-q^5)` is a real number with `A^2 ≤ 1`. -/
theorem e197_A_real (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    ∃ A : ℝ, (A : ℂ) = thetaPhi (-(q:ℂ)) / thetaPhi (-((q:ℂ)^5)) ∧ A ^ 2 ≤ 1 := by
  refine ⟨RNotes.PartI.Chapter02.Entry_2_5_1.s1 q, ?_, ?_⟩
  · have hq50 : 0 < q ^ 5 := pow_pos h0 _
    have hq51 : q ^ 5 < 1 := pow_lt_one₀ h0.le h1 (by norm_num)
    have hphi := e182_phi q h0 h1
    have hphi5 := e182_phi (q ^ 5) hq50 hq51
    have hcast : ((q ^ 5 : ℝ) : ℂ) = (q : ℂ) ^ 5 := by push_cast; ring
    rw [hphi, ← hcast, hphi5]
    simp only [RNotes.PartI.Chapter02.Entry_2_5_1.s1, RNotes.PartI.Chapter02.phi,
      Complex.ofReal_div]
  · have hs := e182_s_ratio q h0 h1
    have hk : 0 < RNotes.PartI.Chapter02.T1RRAnalytic.k q :=
      RNotes.PartI.Chapter02.T1RRAnalytic.k_pos q h0 h1
    have hk1 : RNotes.PartI.Chapter02.T1RRAnalytic.k q < 1 :=
      RNotes.PartI.Chapter02.T1RRAnalytic.k_lt_one q h0 h1
    have hden : 0 < 1 - RNotes.PartI.Chapter02.T1RRAnalytic.k q ^ 2 := by
      nlinarith [mul_pos hk (sub_pos.mpr hk1)]
    calc
      RNotes.PartI.Chapter02.Entry_2_5_1.s1 q ^ 2 =
          (1 - 4 * RNotes.PartI.Chapter02.T1RRAnalytic.k q -
            RNotes.PartI.Chapter02.T1RRAnalytic.k q ^ 2) /
          (1 - RNotes.PartI.Chapter02.T1RRAnalytic.k q ^ 2) := hs
      _ = 1 - 4 * (RNotes.PartI.Chapter02.T1RRAnalytic.k q /
            (1 - RNotes.PartI.Chapter02.T1RRAnalytic.k q ^ 2)) := by
        field_simp [hden.ne']
        ring
      _ ≤ 1 := by
        have hnonneg : 0 ≤ RNotes.PartI.Chapter02.T1RRAnalytic.k q /
            (1 - RNotes.PartI.Chapter02.T1RRAnalytic.k q ^ 2) :=
          div_nonneg hk.le hden.le
        linarith

/-- `L * R` (with `L` the left side of `entry_1_9_1_p07` and `R = ch1R (log q)`)
is a real number `x` with `x < 2`. -/
theorem e197_x_real (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    ∃ x : ℝ, (x : ℂ) =
      (((2 * (Complex.exp (((Real.log q : ℂ) / 5))) ^ 4) *
          ramanujanTheta (-(q:ℂ)) (-((q:ℂ)^9))) /
          thetaPhi (-((q:ℂ)^5))) * ch1R (Real.log q : ℂ) ∧ x < 2 := by
  refine ⟨2 * RNotes.PartI.Chapter02.T1RRAnalytic.k q /
    (1 + RNotes.PartI.Chapter02.T1RRAnalytic.k q), ?_, ?_⟩
  · have hVc := e191c_V_cast q h0 h1
    have hR := e182_R_bridge q h0 h1
    have hreal : (1 + RNotes.PartI.Chapter02.Entry_2_5_1.s1 q) *
        RNotes.PartI.Chapter02.R (q^4) * RNotes.PartI.Chapter02.R q =
        2 * RNotes.PartI.Chapter02.T1RRAnalytic.k q /
          (1 + RNotes.PartI.Chapter02.T1RRAnalytic.k q) := by
      rw [e191c_L8 q h0 h1]
      have hu0 : RNotes.PartI.Chapter02.R q ≠ 0 :=
        ne_of_gt (RNotes.PartI.Chapter02.T1RRAnalytic.R_pos q h0 h1)
      field_simp [hu0]
    rw [← hVc, hR]
    exact_mod_cast hreal.symm
  · have hk := RNotes.PartI.Chapter02.T1RRAnalytic.k_pos q h0 h1
    rw [div_lt_iff₀ (by positivity)]
    nlinarith

/-- `ch1R (log q) ≠ 0` for `0 < q < 1`. -/
theorem e197_R_ne (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    ch1R (Real.log q : ℂ) ≠ 0 := by
  rw [e182_R_bridge q h0 h1]
  exact_mod_cast (ne_of_gt (RNotes.PartI.Chapter02.T1RRAnalytic.R_pos q h0 h1))

end RamanujanLostNotebook.PartI


