-- Prove2me | Definitions.hex_c0.hex_b7.Def_ColomboGeneralK2_OddFiniteBSpline
-- name    : ColomboGeneralK2_OddFiniteBSpline
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T00:42:29.979133+00:00
-- url     : https://prove2.me/theorems/c0b7400f-ecb4-5f28-8349-aa2eaf64768e
-- title:
--   Odd Finite BSpline
-- statement:
--   Definitions and structural lemmas for Odd Finite BSpline, from hkjtsgmc79-boop (see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Positivity of Odd Colombo Determinants via B-Spline Collocation and Pfaffian Identities development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddFiniteBSpline.lean

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
import Definitions.hex_a3.hex_58.Def_ColomboGeneralK2_OddDeBruijnSignatures
set_option autoImplicit true
open scoped BigOperators
namespace ColomboGeneralK2.Odd
noncomputable section
def knotAt {n : Nat} [NeZero n] (K : Fin n → ℝ) (j : Nat) : ℝ :=
  if h : j < n then K ⟨j, h⟩ else K ⟨n - 1, Nat.sub_one_lt (NeZero.ne n)⟩
def shiftVec {n : Nat} (K : Fin (n + 1) → ℝ) : Fin n → ℝ :=
  fun i ↦ K ⟨i + 1, Nat.succ_lt_succ i.isLt⟩
def wLK {n : Nat} [NeZero n] (K : Fin n → ℝ) (i k : Nat) (y : ℝ) : ℝ :=
  if knotAt K (i + k + 1) - knotAt K i = 0 then 0
  else (y - knotAt K i) / (knotAt K (i + k + 1) - knotAt K i)
def wRK {n : Nat} [NeZero n] (K : Fin n → ℝ) (i k : Nat) (y : ℝ) : ℝ :=
  if knotAt K (i + k + 2) - knotAt K (i + 1) = 0 then 0
  else (knotAt K (i + k + 2) - y) / (knotAt K (i + k + 2) - knotAt K (i + 1))
def splineOn {n : Nat} [NeZero n] (K : Fin n → ℝ) : Nat → Nat → ℝ → ℝ
  | i, 0, y => if knotAt K i ≤ y ∧ y < knotAt K (i + 1) then 1 else 0
  | i, k + 1, y =>
      wLK K i k y * splineOn K i k y + wRK K i k y * splineOn K (i + 1) k y
def marsdenPsi {n : Nat} [NeZero n] (K : Fin n → ℝ) (d i : Nat) (t : ℝ) : ℝ :=
  ∏ h : Fin d, (t - knotAt K (i + h + 1))
namespace TwoFanData
end TwoFanData
noncomputable def paperBSpline {m : Nat} (D : TwoFanData m)
    (i : Fin (3 * m - 1)) (y : ℝ) : ℝ :=
  letI : NeZero (4 * m - 2) := ⟨by have hm := D.hm; omega⟩
  splineOn D.openKnot (i : Nat) (m - 2) y
def SamplesInsideAnchors {m : Nat} (D : TwoFanData m)
    (x : Fin (2 * m) → ℝ) : Prop :=
  ∀ i, D.leftAnchor < x i ∧ x i < D.rightAnchor
def bsplineCollocation {m : Nat} (D : TwoFanData m)
    (x : Fin (2 * m) → ℝ) :
    Matrix (Fin (2 * m)) (Fin (3 * m - 1)) ℝ :=
  fun row i => paperBSpline D i (x row)
end
end ColomboGeneralK2.Odd


