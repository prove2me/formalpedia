-- Prove2me | Definitions.hex_4f.hex_eb.Def_ColomboGeneralK2_OddTwoFanSmallSeam
-- name    : ColomboGeneralK2_OddTwoFanSmallSeam
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T00:41:12.597395+00:00
-- url     : https://prove2.me/theorems/4feba90f-f5b0-542c-9672-5711b48cbefa
-- title:
--   Odd Two Fan Small Seam
-- statement:
--   Definitions and structural lemmas for Odd Two Fan Small Seam, from hkjtsgmc79-boop (see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Positivity of Odd Colombo Determinants via B-Spline Collocation and Pfaffian Identities development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanSmallSeam.lean

import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
import Definitions.hex_b9.hex_e3.Def_ColomboGeneralK2_OddSlidingRootBasis
set_option autoImplicit true
open scoped BigOperators
open Finset Matrix Polynomial
namespace ColomboGeneralK2.Odd
noncomputable section
namespace FanMinorWindow
variable {m : Nat} {D : TwoFanData m}
def seamKnot (W : FanMinorWindow D) (k : Nat) : ℝ :=
  if hk : W.rho + k < 4 * m - 2 then
    D.openKnot ⟨W.rho + k, hk⟩
  else 0
def seamA (W : FanMinorWindow D) (j : Nat) : ℝ := W.seamKnot j
def seamB (W : FanMinorWindow D) (i : Nat) : ℝ := W.seamKnot (m - 1 + i)
def seamSliding (W : FanMinorWindow D) (v : Fin W.q) (y : ℝ) : ℝ :=
  Finset.univ.prod (fun h : Fin (m - 2) ↦
    y - D.openKnot (D.slideIndex (W.fanRows v) h))
def seamCommon (W : FanMinorWindow D) (hq : 0 < W.q) (y : ℝ) : ℝ :=
  Finset.univ.prod (fun h : Fin (m - 2) ↦
    if W.q - 1 ≤ (h : Nat) then
      y - D.openKnot (D.slideIndex
        ⟨W.rho, by
          have hrows := W.rows_le
          have hm := D.hm
          change 0 < W.ell + W.b at hq
          change W.rho + (W.ell + W.b) ≤ 3 * m - 1 at hrows
          omega⟩ h)
    else 1)
def seamRawPoints (W : FanMinorWindow D) : Fin W.q → ℝ := fun t ↦
  if ht : (t : Nat) < W.ell then
    D.s ⟨m - W.ell + (t : Nat), by
      have := W.ell_le
      have := t.isLt
      omega⟩
  else
    D.u ⟨W.c + ((t : Nat) - W.ell), by
      have ht' := t.isLt
      change (t : Nat) < W.ell + W.b at ht'
      have hle : W.ell ≤ (t : Nat) := Nat.le_of_not_gt ht
      have := W.cb_le
      omega⟩
def seamBlockRotate (W : FanMinorWindow D) : Equiv.Perm (Fin W.q) :=
  (finRotate W.q) ^ W.ell
def seamPoints (W : FanMinorWindow D) : Fin W.q → ℝ := fun t ↦
  if ht : (t : Nat) < W.b then
    D.u ⟨W.c + (t : Nat), by
      have := W.cb_le
      have := t.isLt
      omega⟩
  else
    D.s ⟨m - W.ell + ((t : Nat) - W.b), by
      have := W.ell_le
      have ht' := t.isLt
      have htb : W.b ≤ (t : Nat) := Nat.le_of_not_gt ht
      change (t : Nat) < W.ell + W.b at ht'
      omega⟩
def seamRightCommon (W : FanMinorWindow D) (_hq : 0 < W.q) (y : ℝ) : ℝ :=
  ∏ h : Fin (m - 2),
    if W.q - 1 ≤ (h : Nat) then W.seamKnot ((h : Nat) + 1) - y else 1
def seamColumnScale (W : FanMinorWindow D) (hq : 0 < W.q) (t : Fin W.q) : ℝ :=
  if (t : Nat) < W.b then
    (-1 : ℝ) ^ (m - 2) * W.seamCommon hq (W.seamPoints t)
  else W.seamCommon hq (W.seamPoints t)
def seamPositiveScale (W : FanMinorWindow D) (hq : 0 < W.q)
    (t : Fin W.q) : ℝ :=
  if (t : Nat) < W.b then W.seamRightCommon hq (W.seamPoints t)
  else W.seamCommon hq (W.seamPoints t)
def seamRawMatrix (W : FanMinorWindow D) : Matrix (Fin W.q) (Fin W.q) ℝ :=
  (twoFanCoefficientMatrix D).submatrix W.fanRows W.fanCols
end FanMinorWindow
end
end ColomboGeneralK2.Odd


