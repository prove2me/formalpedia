-- Prove2me | Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
-- name    : ColomboGeneralK2_OddTwoFanWindows
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T00:40:36.818079+00:00
-- url     : https://prove2.me/theorems/be33b3cd-c2bf-5b3c-a22b-e71680ea6dd7
-- title:
--   Odd Two Fan Windows
-- statement:
--   Definitions and structural lemmas for Odd Two Fan Windows, from hkjtsgmc79-boop (see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Positivity of Odd Colombo Determinants via B-Spline Collocation and Pfaffian Identities development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanWindows.lean

import Definitions.hex_f0.hex_4d.Def_ColomboGeneralK2_OddTwoFanData
import Definitions.hex_13.hex_a8.Def_ColomboGeneralK2_OddDesnanotJacobi
import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Theorems.hex_68.hex_42.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_gapSlot
import Theorems.hex_f5.hex_98.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_succAbove
attribute [local simp] ColomboGeneralK2.Odd.insertGapOrderEmb_apply_gapSlot
attribute [local simp] ColomboGeneralK2.Odd.insertGapOrderEmb_apply_succAbove


set_option autoImplicit true
namespace ColomboGeneralK2.Odd
noncomputable section
structure FanMinorWindow {m : Nat} (D : TwoFanData m) where
  ell : Nat
  c : Nat
  b : Nat
  rho : Nat
  ell_le : ell ≤ m
  cb_le : c + b ≤ m
  rows_le : rho + (ell + b) ≤ 3 * m - 1
namespace FanMinorWindow
variable {m : Nat} {D : TwoFanData m}
def q (W : FanMinorWindow D) : Nat := W.ell + W.b
def fanRows (W : FanMinorWindow D) : Fin W.q ↪o Fin (3 * m - 1) :=
  intervalOrderEmb W.rho W.rows_le
def fanColValue (W : FanMinorWindow D) (t : Fin W.q) : Fin (2 * m) :=
  dite ((t : Nat) < W.ell)
  (fun _ ↦ ⟨m - W.ell + (t : Nat), by
      have := W.ell_le
      have ht' := t.isLt
      omega⟩)
  (fun ht ↦ ⟨m + W.c + ((t : Nat) - W.ell), by
      have ht' := t.isLt
      change (t : Nat) < W.ell + W.b at ht'
      have := W.cb_le
      have hle : W.ell ≤ (t : Nat) := Nat.le_of_not_gt ht
      omega⟩
  )
def fanCols (W : FanMinorWindow D) : Fin W.q ↪o Fin (2 * m) :=
  OrderEmbedding.ofStrictMono W.fanColValue (by
    intro x y hxy
    unfold fanColValue
    by_cases hx : (x : Nat) < W.ell
    · by_cases hy : (y : Nat) < W.ell
      · change (fanColValue W x : Nat) < (fanColValue W y : Nat)
        simp only [fanColValue, dif_pos hx, dif_pos hy, Fin.val_mk]
        exact Nat.add_lt_add_left hxy _
      · change (fanColValue W x : Nat) < (fanColValue W y : Nat)
        simp only [fanColValue, dif_pos hx, dif_neg hy, Fin.val_mk]
        have hle := W.ell_le
        have hylt := y.isLt
        omega
    · by_cases hy : (y : Nat) < W.ell
      · change (fanColValue W x : Nat) < (fanColValue W y : Nat)
        simp only [fanColValue, dif_neg hx, dif_pos hy, Fin.val_mk]
        exfalso
        have hxy' : (x : Nat) ≤ (y : Nat) := hxy.le
        exact hx (lt_of_le_of_lt hxy' hy)
      · change (fanColValue W x : Nat) < (fanColValue W y : Nat)
        simp only [fanColValue, dif_neg hx, dif_neg hy, Fin.val_mk]
        have hxle : W.ell ≤ (x : Nat) := Nat.le_of_not_gt hx
        have hyle : W.ell ≤ (y : Nat) := Nat.le_of_not_gt hy
        omega)
def fanMinor (W : FanMinorWindow D) : ℝ :=
  matrixMinor (twoFanCoefficientMatrix D) W.fanRows W.fanCols
def firstLeft (W : FanMinorWindow D) (hell : 0 < W.ell) : Fin m :=
  ⟨m - W.ell, by
    have := W.ell_le
    omega⟩
def lastRight (W : FanMinorWindow D) (hb : 0 < W.b) : Fin m :=
  ⟨W.c + W.b - 1, by
    have := W.cb_le
    omega⟩
def lower (W : FanMinorWindow D) (hb : 0 < W.b) : Nat :=
  m + (D.beta (W.lastRight hb) : Nat) - W.q
def upper (W : FanMinorWindow D) (hell : 0 < W.ell) : Nat :=
  D.alpha (W.firstLeft hell)
end FanMinorWindow
end
end ColomboGeneralK2.Odd


