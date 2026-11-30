-- Prove2me | Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
-- name    : ColomboGeneralK2_OddStaircaseSupport
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T00:16:08.878165+00:00
-- url     : https://prove2.me/theorems/66779fb3-a26a-46b9-aa77-31dfd39310ef
-- title:
--   Odd Staircase Support
-- statement:
--   Definitions and structural lemmas for Odd Staircase Support, from hkjtsgmc79-boop (see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Positivity of Odd Colombo Determinants via B-Spline Collocation and Pfaffian Identities development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircaseSupport.lean

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Finset.Fin
set_option autoImplicit true
open scoped BigOperators
namespace ColomboGeneralK2.Odd
def matrixMinor {r c k : Nat} (A : Matrix (Fin r) (Fin c) ℝ)
    (rows : Fin k ↪o Fin r) (cols : Fin k ↪o Fin c) : ℝ :=
  (A.submatrix rows cols).det
@[simp]
theorem matrixMinor_zero {r c : Nat} (A : Matrix (Fin r) (Fin c) ℝ)
    (rows : Fin 0 ↪o Fin r) (cols : Fin 0 ↪o Fin c) :
    matrixMinor A rows cols = 1 := by
  simp [matrixMinor]
@[simp]
theorem matrixMinor_one {r c : Nat} (A : Matrix (Fin r) (Fin c) ℝ)
    (rows : Fin 1 ↪o Fin r) (cols : Fin 1 ↪o Fin c) :
    matrixMinor A rows cols = A (rows 0) (cols 0) := by
  simp [matrixMinor]
def IsTotallyNonnegative {r c : Nat} (A : Matrix (Fin r) (Fin c) ℝ) : Prop :=
  ∀ (k : Nat) (rows : Fin k ↪o Fin r) (cols : Fin k ↪o Fin c),
    0 ≤ matrixMinor A rows cols
structure MonotoneColumnIntervalSupport {r c : Nat}
    (A : Matrix (Fin r) (Fin c) ℝ) where
  lo : Fin c → Fin r
  hi : Fin c → Fin r
  lo_mono : Monotone lo
  hi_mono : Monotone hi
  entry_pos : ∀ i j, lo j ≤ i → i ≤ hi j → 0 < A i j
  entry_zero : ∀ i j, (i < lo j ∨ hi j < i) → A i j = 0
def DiagonalSupported {r c : Nat} {A : Matrix (Fin r) (Fin c) ℝ}
    (S : MonotoneColumnIntervalSupport A) {k : Nat}
    (rows : Fin k ↪o Fin r) (cols : Fin k ↪o Fin c) : Prop :=
  ∀ t, S.lo (cols t) ≤ rows t ∧ rows t ≤ S.hi (cols t)
theorem DiagonalSupported.comp {r c k l : Nat}
    {A : Matrix (Fin r) (Fin c) ℝ} {S : MonotoneColumnIntervalSupport A}
    {rows : Fin k ↪o Fin r} {cols : Fin k ↪o Fin c}
    (h : DiagonalSupported S rows cols) (e : Fin l ↪o Fin k) :
    DiagonalSupported S (e.comp rows) (e.comp cols) := by
  intro t
  exact h (e t)
def intervalOrderEmb {k n : Nat} (start : Nat) (h : start + k ≤ n) :
    Fin k ↪o Fin n :=
  (Fin.natAddOrderEmb start).comp (Fin.castLEOrderEmb h)
@[simp]
theorem intervalOrderEmb_val {k n : Nat} (start : Nat) (h : start + k ≤ n)
    (i : Fin k) :
    ((intervalOrderEmb start h i : Fin n) : Nat) = start + (i : Nat) := by
  rfl
def gapSlot {k : Nat} (i : Fin k) : Fin (k + 2) :=
  i.castSucc.succ
def gapValue {k n : Nat} (e : Fin (k + 1) ↪o Fin n) (i : Fin k)
    (hgap : (e i.castSucc : Nat) + 1 < (e i.succ : Nat)) : Fin n :=
  ⟨(e i.castSucc : Nat) + 1, by
    have hlt := (e i.succ).isLt
    omega⟩
def insertGapFun {k n : Nat} (e : Fin (k + 1) ↪o Fin n) (i : Fin k)
    (hgap : (e i.castSucc : Nat) + 1 < (e i.succ : Nat)) :
    Fin (k + 2) → Fin n :=
  Fin.insertNth (gapSlot i) (gapValue e i hgap) e
theorem insertGapFun_strictMono {k n : Nat} (e : Fin (k + 1) ↪o Fin n)
    (i : Fin k) (hgap : (e i.castSucc : Nat) + 1 < (e i.succ : Nat)) :
    StrictMono (insertGapFun e i hgap) := by
  rw [Fin.strictMono_iff_lt_succ]
  intro x
  have hslotLast : gapSlot i < Fin.last (k + 1) := by
    change (i : Nat) + 1 < k + 1
    exact Nat.add_lt_add_right i.isLt 1
  have hslotPos : (0 : Fin (k + 2)) < gapSlot i := by
    change 0 < (i : Nat) + 1
    omega
  by_cases hxi : (x : Nat) < (i : Nat)
  · have hx0 : x.castSucc < gapSlot i := by
      change (x : Nat) < (i : Nat) + 1
      omega
    have hx1 : x.succ < gapSlot i := by
      change (x : Nat) + 1 < (i : Nat) + 1
      omega
    rw [insertGapFun, ← Fin.succAbove_castPred_of_lt (gapSlot i) x.castSucc hx0,
      ← Fin.succAbove_castPred_of_lt (gapSlot i) x.succ hx1,
      Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
    have hidx : x.castSucc.castPred (Fin.ne_of_lt (lt_trans hx0 hslotLast)) <
        x.succ.castPred (Fin.ne_of_lt (lt_trans hx1 hslotLast)) := by
      change (x : Nat) < (x : Nat) + 1
      omega
    exact e.strictMono hidx
  · by_cases hix : (x : Nat) = (i : Nat)
    · have hx0 : x.castSucc < gapSlot i := by
        change (x : Nat) < (i : Nat) + 1
        omega
      have hx1 : x.succ = gapSlot i := by
        apply Fin.ext
        change (x : Nat) + 1 = (i : Nat) + 1
        omega
      rw [insertGapFun, ← Fin.succAbove_castPred_of_lt (gapSlot i) x.castSucc hx0,
        Fin.insertNth_apply_succAbove, hx1, Fin.insertNth_apply_same]
      have heq : x.castSucc.castPred
          (Fin.ne_of_lt (lt_trans hx0 hslotLast)) = i.castSucc := by
        apply Fin.ext
        exact hix
      have hv : e i.castSucc < gapValue e i hgap := by
        change (e i.castSucc : Nat) < (e i.castSucc : Nat) + 1
        omega
      rw [heq]
      exact hv
    · by_cases hxip : (x : Nat) = (i : Nat) + 1
      · have hx0 : x.castSucc = gapSlot i := by
          apply Fin.ext
          exact hxip
        have hx1 : gapSlot i < x.succ := by
          change (i : Nat) + 1 < (x : Nat) + 1
          omega
        rw [insertGapFun, hx0, Fin.insertNth_apply_same,
          ← Fin.succAbove_pred_of_lt (gapSlot i) x.succ hx1,
          Fin.insertNth_apply_succAbove]
        have heq : x.succ.pred (Fin.ne_zero_of_lt (lt_trans hslotPos hx1)) = i.succ := by
          apply Fin.ext
          change (x : Nat) = (i : Nat) + 1
          exact hxip
        rw [heq]
        exact hgap
      · have hx0 : gapSlot i < x.castSucc := by
          change (i : Nat) + 1 < (x : Nat)
          omega
        have hx1 : gapSlot i < x.succ := by
          change (i : Nat) + 1 < (x : Nat) + 1
          omega
        rw [insertGapFun, Fin.insertNth_apply_above hx0,
          Fin.insertNth_apply_above hx1]
        have hidx : x.castSucc.pred (Fin.ne_zero_of_lt (lt_trans hslotPos hx0)) <
            x.succ.pred (Fin.ne_zero_of_lt (lt_trans hslotPos hx1)) := by
          change (x : Nat) - 1 < (x : Nat)
          omega
        simpa using e.strictMono hidx
def insertGapOrderEmb {k n : Nat} (e : Fin (k + 1) ↪o Fin n) (i : Fin k)
    (hgap : (e i.castSucc : Nat) + 1 < (e i.succ : Nat)) :
    Fin (k + 2) ↪o Fin n :=
  OrderEmbedding.ofStrictMono (insertGapFun e i hgap)
    (insertGapFun_strictMono e i hgap)
def SupportedSolidMinorsPositive {r c : Nat}
    {A : Matrix (Fin r) (Fin c) ℝ}
    (S : MonotoneColumnIntervalSupport A) : Prop :=
  ∀ (k rowStart colStart : Nat)
    (hrow : rowStart + k ≤ r) (hcol : colStart + k ≤ c),
    DiagonalSupported S
        (intervalOrderEmb rowStart hrow) (intervalOrderEmb colStart hcol) →
      0 < matrixMinor A
        (intervalOrderEmb rowStart hrow) (intervalOrderEmb colStart hcol)
end ColomboGeneralK2.Odd


