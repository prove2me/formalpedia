-- Prove2me | Definitions.hex_6e.hex_fe.Def_ColomboGeneralK2_OddOneFanMinors
-- name    : ColomboGeneralK2_OddOneFanMinors
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T00:42:00.318134+00:00
-- url     : https://prove2.me/theorems/6efea177-d41a-51d5-b8cd-d390073970a1
-- title:
--   Odd One Fan Minors
-- statement:
--   Definitions and structural lemmas for Odd One Fan Minors, from hkjtsgmc79-boop (see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Positivity of Odd Colombo Determinants via B-Spline Collocation and Pfaffian Identities development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOneFanMinors.lean

import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
import Definitions.hex_b9.hex_e3.Def_ColomboGeneralK2_OddSlidingRootBasis
set_option autoImplicit true
open scoped BigOperators
open Finset Matrix Polynomial
namespace ColomboGeneralK2.Odd
noncomputable section
inductive OneFanSide where
  | left
  | right
deriving DecidableEq, Repr
structure OneFanWindow {m : Nat} (D : TwoFanData m) where
  side : OneFanSide
  c : Nat
  q : Nat
  rho : Nat
  cq_le : c + q ≤ m
  rows_le : rho + q ≤ 3 * m - 1
namespace OneFanWindow
variable {m : Nat} {D : TwoFanData m}
def rows (W : OneFanWindow D) : Fin W.q ↪o Fin (3 * m - 1) :=
  intervalOrderEmb W.rho W.rows_le
def cols (W : OneFanWindow D) : Fin W.q ↪o Fin (2 * m) :=
  match W.side with
  | .left => OrderEmbedding.ofStrictMono (fun t ↦
      ⟨W.c + (t : Nat), by
        have := W.cq_le
        have := t.isLt
        omega⟩) (by
      intro x y hxy
      change W.c + (x : Nat) < W.c + (y : Nat)
      exact Nat.add_lt_add_left hxy _)
  | .right => OrderEmbedding.ofStrictMono (fun t ↦
      ⟨m + W.c + (t : Nat), by
        have := W.cq_le
        have := t.isLt
        omega⟩) (by
      intro x y hxy
      change m + W.c + (x : Nat) < m + W.c + (y : Nat)
      exact Nat.add_lt_add_left hxy _)
def minor (W : OneFanWindow D) : ℝ :=
  matrixMinor (twoFanCoefficientMatrix D) W.rows W.cols
def leftPoints (W : OneFanWindow D) : Fin W.q → ℝ := fun t ↦
  D.s ⟨W.c + (t : Nat), by
    have := W.cq_le
    have := t.isLt
    omega⟩
def rightPoints (W : OneFanWindow D) : Fin W.q → ℝ := fun t ↦
  D.u ⟨W.c + (t : Nat), by
    have := W.cq_le
    have := t.isLt
    omega⟩
def firstLabel (W : OneFanWindow D) (hq : 0 < W.q) : Fin m :=
  ⟨W.c, by
    have := W.cq_le
    omega⟩
def lastLabel (W : OneFanWindow D) (hq : 0 < W.q) : Fin m :=
  ⟨W.c + W.q - 1, by
    have := W.cq_le
    omega⟩
def fullSlidingAt (D : TwoFanData m) (i : Fin (3 * m - 1)) (y : ℝ) : ℝ :=
  Finset.univ.prod (fun h : Fin (m - 2) ↦
    y - D.openKnot (D.slideIndex i h))
def rootAt (W : OneFanWindow D) (n : Nat) : ℝ :=
  if hn : W.rho + n < 4 * m - 2 then
    D.openKnot ⟨W.rho + n, hn⟩
  else 0
def smallA (W : OneFanWindow D) (n : Nat) : ℝ := W.rootAt n
def smallB (W : OneFanWindow D) (n : Nat) : ℝ := W.rootAt (m - 1 + n)
def smallCommon (W : OneFanWindow D) (y : ℝ) : ℝ :=
  (Ico W.q (m - 1)).prod (fun n ↦ y - W.rootAt n)
def smallCommonRightMagnitude (W : OneFanWindow D) (y : ℝ) : ℝ :=
  (Ico W.q (m - 1)).prod (fun n ↦ W.rootAt n - y)
def rightScale (W : OneFanWindow D) (p : Fin W.q) : ℝ :=
  (-1 : ℝ) ^ (m - 2) * W.smallCommon (W.rightPoints p)
def leftFullWindow (D : TwoFanData m) : OneFanWindow D where
  side := .left
  c := 0
  q := m
  rho := 0
  cq_le := by omega
  rows_le := by
    have hm := D.hm
    omega
def leftFullCofactorWindow (D : TwoFanData m) : OneFanWindow D where
  side := .left
  c := 1
  q := m - 1
  rho := 1
  cq_le := by
    have hm := D.hm
    omega
  rows_le := by
    have hm := D.hm
    omega
def rightFullWindow (D : TwoFanData m) : OneFanWindow D where
  side := .right
  c := 0
  q := m
  rho := 2 * m - 1
  cq_le := by omega
  rows_le := by
    have hm := D.hm
    omega
def rightFullCofactorWindow (D : TwoFanData m) : OneFanWindow D where
  side := .right
  c := 0
  q := m - 1
  rho := 2 * m - 1
  cq_le := by
    have hm := D.hm
    omega
  rows_le := by
    have hm := D.hm
    omega
end OneFanWindow
end
end ColomboGeneralK2.Odd


