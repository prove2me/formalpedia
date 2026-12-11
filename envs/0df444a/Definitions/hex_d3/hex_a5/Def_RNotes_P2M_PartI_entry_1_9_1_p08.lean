-- Prove2me | Definitions.hex_d3.hex_a5.Def_RNotes_P2M_PartI_entry_1_9_1_p08
-- name    : RNotes_P2M_PartI_entry_1_9_1_p08
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-11T01:44:52.733889+00:00
-- url     : https://prove2.me/theorems/d3a5ce60-34be-5e10-9b73-93caad7af344
-- title:
--   Lost Notebook formalization support module P2M.PartI.entry_1_9_1_p08
-- statement:
--   Support module `RNotes.P2M.PartI.entry_1_9_1_p08` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 2 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.entry_1_9_1_p08 of the rnote repository at latest.

import Definitions.hex_18.hex_45.Def_RamanujanLostNotebook_PartI_shared_ramanujanTheta
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi
import Mathlib
import Definitions.hex_7b.hex_c6.Def_RNotes_PartI_Chapter02_RRClassInvariantCore
import Definitions.hex_3f.hex_5a.Def_RNotes_PartI_Chapter11_Entry_11_3_2_Proof
import Definitions.hex_a9.hex_64.Def_RNotes_PartII_Chapter01_Entry_1_7_13

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_1_9_1_p08`

Title: U1, V1 dissection component 8.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Entry 1.9.1, p. 40, unnumbered product.
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

private theorem e191p08_phi (x : ℂ) :
    thetaPhi x = RNotes.ramanujanTheta x x := by
  calc
    thetaPhi x = RNotes.PartI.Chapter11.phi x := by
      unfold thetaPhi RNotes.PartI.Chapter11.phi
      apply tsum_congr
      intro n
      have hn : ((n.natAbs ^ 2 : ℕ) : ℤ) = n ^ 2 := by
        push_cast
        exact sq_abs n
      rw [← zpow_natCast, hn]
    _ = _ := RNotes.PartI.Chapter11.Entry_11_3_2_Proof.phi_eq_theta x

theorem entry_1_9_1_p08 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    (((((-2) * (Complex.exp (((Real.log q : ℂ) / 5)))) * (ramanujanTheta ((-((q : ℂ) ^ 3))) ((-((q : ℂ) ^ 7))))) / (thetaPhi ((-((q : ℂ) ^ 5))))) * (((2 * ((Complex.exp (((Real.log q : ℂ) / 5))) ^ 4)) * (ramanujanTheta ((-(q : ℂ))) ((-((q : ℂ) ^ 9))))) / (thetaPhi ((-((q : ℂ) ^ 5)))))) = ((((thetaPhi ((-(q : ℂ)))) / (thetaPhi ((-((q : ℂ) ^ 5))))) ^ 2) - 1) := by
  let z : ℂ := (q : ℂ)
  let r : ℂ := Complex.exp ((Real.log q : ℂ) / 5)
  let A : ℂ := ramanujanTheta (-(z ^ 3)) (-(z ^ 7))
  let B : ℂ := ramanujanTheta (-z) (-(z ^ 9))
  let C : ℂ := thetaPhi (-(z ^ 5))
  let D : ℂ := thetaPhi (-z)
  have hz : ‖z‖ < 1 := by
    dsimp [z]
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0] using h1
  have hz5 : ‖z ^ 5‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) hz (by decide)
  have hC : C ≠ 0 := by
    dsimp [C]
    rw [e191p08_phi]
    change RNotes.PartII.Chapter01.Entry_1_4_9.phiNeg (z ^ 5) ≠ 0
    exact RNotes.PartII.Chapter01.Entry_1_7_13.phiNeg_ne_zero
      (z ^ 5) hz5
  have hroot : r ^ 5 = z := by
    dsimp [r, z]
    rw [← Complex.exp_nat_mul]
    have hmul :
        (5 : ℂ) * ((Real.log q : ℂ) / 5) = (Real.log q : ℂ) := by ring
    norm_num at hmul ⊢
    rw [hmul, ← Complex.ofReal_exp, Real.exp_log h0]
  have hs0 := RNotes.PartI.Chapter02.RRClassInvariantCore.square_dissection
    (-z) (by simpa only [norm_neg] using hz)
  rw [show (-z) ^ 5 = -(z ^ 5) by ring,
      show (-z) ^ 9 = -(z ^ 9) by ring,
      show (-z) ^ 3 = -(z ^ 3) by ring,
      show (-z) ^ 7 = -(z ^ 7) by ring] at hs0
  rw [← e191p08_phi (-z), ← e191p08_phi (-(z ^ 5))] at hs0
  have hswap :
      (4 : ℂ) * (-z) * B * A = (4 : ℂ) * (-z) * A * B := by ring
  have hs0' : D ^ 2 - C ^ 2 = (4 : ℂ) * (-z) * A * B := by
    simpa only [D, C, A, B,
      RamanujanLostNotebook.PartI.ramanujanTheta,
      RNotes.ramanujanTheta, RNotes.ramanujanThetaTerm,
      RNotes.thetaForwardExponent, RNotes.thetaBackwardExponent] using
      (hs0.trans hswap)
  have hs : D ^ 2 - C ^ 2 = (-4 : ℂ) * z * A * B := by
    calc
      D ^ 2 - C ^ 2 = (4 : ℂ) * (-z) * A * B := hs0'
      _ = _ := by ring
  change ((-2 : ℂ) * r * A / C) *
      ((2 : ℂ) * r ^ 4 * B / C) = (D / C) ^ 2 - 1
  calc
    ((-2 : ℂ) * r * A / C) * ((2 : ℂ) * r ^ 4 * B / C) =
        ((-4 : ℂ) * r ^ 5 * A * B) / C ^ 2 := by
          field_simp [hC] <;> ring
    _ = ((-4 : ℂ) * z * A * B) / C ^ 2 := by rw [hroot]
    _ = (D ^ 2 - C ^ 2) / C ^ 2 := by rw [hs]
    _ = (D / C) ^ 2 - 1 := by
      field_simp [hC] <;> ring
end RamanujanLostNotebook.PartI


