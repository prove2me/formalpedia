-- Prove2me | Definitions.hex_f0.hex_4d.Def_ColomboGeneralK2_OddTwoFanData
-- name    : ColomboGeneralK2_OddTwoFanData
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T00:40:09.876629+00:00
-- url     : https://prove2.me/theorems/f04d93ac-d60d-5cbf-bea7-f919167cd407
-- title:
--   Odd Two Fan Data
-- statement:
--   Definitions and structural lemmas for Odd Two Fan Data, from hkjtsgmc79-boop (see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Positivity of Odd Colombo Determinants via B-Spline Collocation and Pfaffian Identities development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanData.lean

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Theorems.hex_52.hex_b2.Thm_ColomboGeneralK2_Odd_DiagonalSupported_entry_pos
import Theorems.hex_68.hex_42.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_gapSlot
import Theorems.hex_f5.hex_98.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_succAbove
attribute [local simp] ColomboGeneralK2.Odd.insertGapOrderEmb_apply_gapSlot
attribute [local simp] ColomboGeneralK2.Odd.insertGapOrderEmb_apply_succAbove


set_option autoImplicit true
open scoped BigOperators
namespace ColomboGeneralK2.Odd
noncomputable section
structure DyckMerge (m : Nat) where
  rank : Fin m ⊕ Fin m ≃ Fin (2 * m)
  left_strict : StrictMono (fun j : Fin m ↦ rank (Sum.inl j))
  right_strict : StrictMono (fun j : Fin m ↦ rank (Sum.inr j))
  paired : ∀ j : Fin m, rank (Sum.inl j) < rank (Sum.inr j)
structure TwoFanData (m : Nat) where
  hm : 2 ≤ m
  merge : DyckMerge m
  z : Fin (2 * m) → ℝ
  z_strict : StrictMono z
  leftAnchor : ℝ
  rightAnchor : ℝ
  leftAnchor_lt : ∀ q, leftAnchor < z q
  lt_rightAnchor : ∀ q, z q < rightAnchor
def TwoFanData.alpha {m : Nat} (D : TwoFanData m) (j : Fin m) : Fin (2 * m) :=
  D.merge.rank (Sum.inl j)
def TwoFanData.beta {m : Nat} (D : TwoFanData m) (j : Fin m) : Fin (2 * m) :=
  D.merge.rank (Sum.inr j)
def TwoFanData.s {m : Nat} (D : TwoFanData m) (j : Fin m) : ℝ :=
  D.z (D.alpha j)
def TwoFanData.u {m : Nat} (D : TwoFanData m) (j : Fin m) : ℝ :=
  D.z (D.beta j)
def twoFanColumnEquiv (m : Nat) : Fin m ⊕ Fin m ≃ Fin (2 * m) :=
  finSumFinEquiv.trans (finCongr (by omega))
def TwoFanData.openKnot {m : Nat} (D : TwoFanData m) :
    Fin (4 * m - 2) → ℝ := fun i ↦
  if hA : (i : Nat) < m - 1 then D.leftAnchor
  else if hZ : (i : Nat) < 3 * m - 1 then
    D.z ⟨(i : Nat) - (m - 1), by
      have hi := i.isLt
      omega⟩
  else D.rightAnchor
def TwoFanData.slideIndex {m : Nat} (D : TwoFanData m)
    (i : Fin (3 * m - 1)) (h : Fin (m - 2)) : Fin (4 * m - 2) :=
  ⟨(i : Nat) + (h : Nat) + 1, by
    have hi := i.isLt
    have hh := h.isLt
    have hm := D.hm
    omega⟩
def TwoFanData.leftCoefficient {m : Nat} (D : TwoFanData m)
    (i : Fin (3 * m - 1)) (j : Fin m) : ℝ :=
  if (i : Nat) ≤ (D.alpha j : Nat) then
    Finset.univ.prod (fun h : Fin (m - 2) ↦
      D.s j - D.openKnot (D.slideIndex i h))
  else 0
def TwoFanData.rightCoefficient {m : Nat} (D : TwoFanData m)
    (i : Fin (3 * m - 1)) (j : Fin m) : ℝ :=
  if m - 1 + (D.beta j : Nat) ≤ (i : Nat) then
    Finset.univ.prod (fun h : Fin (m - 2) ↦
      D.openKnot (D.slideIndex i h) - D.u j)
  else 0
def twoFanCoefficientMatrix {m : Nat} (D : TwoFanData m) :
    Matrix (Fin (3 * m - 1)) (Fin (2 * m)) ℝ := fun i col ↦
  match (twoFanColumnEquiv m).symm col with
  | Sum.inl j => D.leftCoefficient i j
  | Sum.inr j => D.rightCoefficient i j
theorem TwoFanData.alpha_strictMono {m : Nat} (D : TwoFanData m) :
    StrictMono D.alpha :=
  D.merge.left_strict
theorem TwoFanData.beta_strictMono {m : Nat} (D : TwoFanData m) :
    StrictMono D.beta :=
  D.merge.right_strict
theorem TwoFanData.openKnot_slide_lt_s {m : Nat} (D : TwoFanData m)
    (i : Fin (3 * m - 1)) (j : Fin m) (h : Fin (m - 2))
    (hi : (i : Nat) ≤ (D.alpha j : Nat)) :
    D.openKnot (D.slideIndex i h) < D.s j := by
  unfold TwoFanData.openKnot
  dsimp only [TwoFanData.slideIndex]
  by_cases hA : (i : Nat) + (h : Nat) + 1 < m - 1
  · simp only [hA, ↓reduceDIte]
    change D.leftAnchor < D.z (D.alpha j)
    exact D.leftAnchor_lt (D.alpha j)
  · simp only [hA, ↓reduceDIte]
    by_cases hZ : (i : Nat) + (h : Nat) + 1 < 3 * m - 1
    · simp only [hZ, ↓reduceDIte]
      change D.z ⟨((i : Nat) + (h : Nat) + 1) - (m - 1), _⟩ <
        D.z (D.alpha j)
      apply D.z_strict
      change ((i : Nat) + (h : Nat) + 1) - (m - 1) < (D.alpha j : Nat)
      rw [Nat.sub_lt_iff_lt_add (Nat.le_of_not_gt hA)]
      have hh := h.isLt
      have ha := (D.alpha j).isLt
      have hm := D.hm
      have hm' : m - 2 + 2 = m := Nat.sub_add_cancel hm
      omega
    · simp only [hZ, ↓reduceDIte]
      exfalso
      have hi' := i.isLt
      have hh := h.isLt
      have ha := (D.alpha j).isLt
      have hm := D.hm
      have hm' : m - 2 + 2 = m := Nat.sub_add_cancel hm
      omega
theorem TwoFanData.u_lt_openKnot_slide {m : Nat} (D : TwoFanData m)
    (i : Fin (3 * m - 1)) (j : Fin m) (h : Fin (m - 2))
    (hi : m - 1 + (D.beta j : Nat) ≤ (i : Nat)) :
    D.u j < D.openKnot (D.slideIndex i h) := by
  unfold TwoFanData.openKnot
  dsimp only [TwoFanData.slideIndex]
  by_cases hA : (i : Nat) + (h : Nat) + 1 < m - 1
  · exfalso
    have hh := h.isLt
    have hb := (D.beta j).isLt
    have hm := D.hm
    have hm' : m - 2 + 2 = m := Nat.sub_add_cancel hm
    omega
  · simp only [hA, ↓reduceDIte]
    by_cases hZ : (i : Nat) + (h : Nat) + 1 < 3 * m - 1
    · simp only [hZ, ↓reduceDIte]
      change D.z (D.beta j) <
        D.z ⟨((i : Nat) + (h : Nat) + 1) - (m - 1), _⟩
      apply D.z_strict
      change (D.beta j : Nat) < ((i : Nat) + (h : Nat) + 1) - (m - 1)
      rw [Nat.lt_sub_iff_add_lt]
      have hh := h.isLt
      have hb := (D.beta j).isLt
      have hm := D.hm
      have hm' : m - 2 + 2 = m := Nat.sub_add_cancel hm
      omega
    · simp only [hZ, ↓reduceDIte]
      change D.z (D.beta j) < D.rightAnchor
      exact D.lt_rightAnchor (D.beta j)
theorem TwoFanData.leftCoefficient_eq_zero_of_lt {m : Nat} (D : TwoFanData m)
    (i : Fin (3 * m - 1)) (j : Fin m)
    (hi : (D.alpha j : Nat) < (i : Nat)) : D.leftCoefficient i j = 0 := by
  simp [TwoFanData.leftCoefficient, Nat.not_le_of_lt hi]
theorem TwoFanData.rightCoefficient_eq_zero_of_lt {m : Nat} (D : TwoFanData m)
    (i : Fin (3 * m - 1)) (j : Fin m)
    (hi : (i : Nat) < m - 1 + (D.beta j : Nat)) : D.rightCoefficient i j = 0 := by
  simp [TwoFanData.rightCoefficient, Nat.not_le_of_lt hi]
theorem TwoFanData.leftCoefficient_pos {m : Nat} (D : TwoFanData m)
    (i : Fin (3 * m - 1)) (j : Fin m)
    (hi : (i : Nat) ≤ (D.alpha j : Nat)) : 0 < D.leftCoefficient i j := by
  rw [TwoFanData.leftCoefficient, if_pos hi]
  apply Finset.prod_pos
  intro h _
  exact sub_pos.mpr (D.openKnot_slide_lt_s i j h hi)
theorem TwoFanData.rightCoefficient_pos {m : Nat} (D : TwoFanData m)
    (i : Fin (3 * m - 1)) (j : Fin m)
    (hi : m - 1 + (D.beta j : Nat) ≤ (i : Nat)) :
    0 < D.rightCoefficient i j := by
  rw [TwoFanData.rightCoefficient, if_pos hi]
  apply Finset.prod_pos
  intro h _
  exact sub_pos.mpr (D.u_lt_openKnot_slide i j h hi)
@[simp] theorem twoFanCoefficientMatrix_left_apply {m : Nat}
    (D : TwoFanData m) (i : Fin (3 * m - 1)) (j : Fin m) :
    twoFanCoefficientMatrix D i (twoFanColumnEquiv m (Sum.inl j)) =
      D.leftCoefficient i j := by
  simp [twoFanCoefficientMatrix]
@[simp] theorem twoFanCoefficientMatrix_right_apply {m : Nat}
    (D : TwoFanData m) (i : Fin (3 * m - 1)) (j : Fin m) :
    twoFanCoefficientMatrix D i (twoFanColumnEquiv m (Sum.inr j)) =
      D.rightCoefficient i j := by
  simp [twoFanCoefficientMatrix]
def TwoFanData.coefficientLo {m : Nat} (D : TwoFanData m) :
    Fin (2 * m) → Fin (3 * m - 1) := fun col ↦
  match (twoFanColumnEquiv m).symm col with
  | Sum.inl _ => ⟨0, by have hm := D.hm; omega⟩
  | Sum.inr j => ⟨m - 1 + (D.beta j : Nat), by
      have hb := (D.beta j).isLt
      have hm := D.hm
      omega⟩
def TwoFanData.coefficientHi {m : Nat} (D : TwoFanData m) :
    Fin (2 * m) → Fin (3 * m - 1) := fun col ↦
  match (twoFanColumnEquiv m).symm col with
  | Sum.inl j => ⟨(D.alpha j : Nat), by
      have ha := (D.alpha j).isLt
      have hm := D.hm
      omega⟩
  | Sum.inr _ => ⟨3 * m - 2, by have hm := D.hm; omega⟩
theorem twoFanCoefficientMatrix_left_pos {m : Nat} (D : TwoFanData m)
    (i : Fin (3 * m - 1)) (j : Fin m) (hi : (i : Nat) ≤ (D.alpha j : Nat)) :
    0 < twoFanCoefficientMatrix D i (twoFanColumnEquiv m (Sum.inl j)) := by
  simpa using D.leftCoefficient_pos i j hi
theorem twoFanCoefficientMatrix_right_pos {m : Nat} (D : TwoFanData m)
    (i : Fin (3 * m - 1)) (j : Fin m)
    (hi : m - 1 + (D.beta j : Nat) ≤ (i : Nat)) :
    0 < twoFanCoefficientMatrix D i (twoFanColumnEquiv m (Sum.inr j)) := by
  simpa using D.rightCoefficient_pos i j hi
theorem twoFanCoefficientMatrix_left_zero {m : Nat} (D : TwoFanData m)
    (i : Fin (3 * m - 1)) (j : Fin m) (hi : (D.alpha j : Nat) < (i : Nat)) :
    twoFanCoefficientMatrix D i (twoFanColumnEquiv m (Sum.inl j)) = 0 := by
  simpa using D.leftCoefficient_eq_zero_of_lt i j hi
theorem twoFanCoefficientMatrix_right_zero {m : Nat} (D : TwoFanData m)
    (i : Fin (3 * m - 1)) (j : Fin m)
    (hi : (i : Nat) < m - 1 + (D.beta j : Nat)) :
    twoFanCoefficientMatrix D i (twoFanColumnEquiv m (Sum.inr j)) = 0 := by
  simpa using D.rightCoefficient_eq_zero_of_lt i j hi
def twoFanCoefficientMatrix_intervalSupport {m : Nat} (D : TwoFanData m) :
    MonotoneColumnIntervalSupport (twoFanCoefficientMatrix D) where
  lo := D.coefficientLo
  hi := D.coefficientHi
  lo_mono := by
    intro a b hab
    let qa := (twoFanColumnEquiv m).symm a
    let qb := (twoFanColumnEquiv m).symm b
    have ha : twoFanColumnEquiv m qa = a :=
      (twoFanColumnEquiv m).apply_symm_apply a
    have hb : twoFanColumnEquiv m qb = b :=
      (twoFanColumnEquiv m).apply_symm_apply b
    rw [← ha, ← hb] at hab ⊢
    rcases qa with j | j <;> rcases qb with k | k
    · simp [TwoFanData.coefficientLo]
    · simp [TwoFanData.coefficientLo]
    · exfalso
      have hjk := hab
      change m + (j : Nat) ≤ (k : Nat) at hjk
      have hk := k.isLt
      omega
    · have hjkShift := Fin.le_iff_val_le_val.mp hab
      change m + (j : Nat) ≤ m + (k : Nat) at hjkShift
      have hjk : j ≤ k := by
        apply Fin.le_iff_val_le_val.mpr
        omega
      simp only [TwoFanData.coefficientLo, Equiv.symm_apply_apply]
      change m - 1 + (D.beta j : Nat) ≤ m - 1 + (D.beta k : Nat)
      exact Nat.add_le_add_left (D.beta_strictMono.monotone hjk) _
  hi_mono := by
    intro a b hab
    let qa := (twoFanColumnEquiv m).symm a
    let qb := (twoFanColumnEquiv m).symm b
    have ha : twoFanColumnEquiv m qa = a :=
      (twoFanColumnEquiv m).apply_symm_apply a
    have hb : twoFanColumnEquiv m qb = b :=
      (twoFanColumnEquiv m).apply_symm_apply b
    rw [← ha, ← hb] at hab ⊢
    rcases qa with j | j <;> rcases qb with k | k
    · have hjk := hab
      change (j : Nat) ≤ (k : Nat) at hjk
      simp only [TwoFanData.coefficientHi, Equiv.symm_apply_apply]
      exact D.alpha_strictMono.monotone hjk
    · simp only [TwoFanData.coefficientHi, Equiv.symm_apply_apply]
      change (D.alpha j : Nat) ≤ 3 * m - 2
      have ha := (D.alpha j).isLt
      omega
    · exfalso
      have hjk := hab
      change m + (j : Nat) ≤ (k : Nat) at hjk
      have hk := k.isLt
      omega
    · simp [TwoFanData.coefficientHi]
  entry_pos := by
    intro i col hlo hhi
    let q := (twoFanColumnEquiv m).symm col
    have hcol : twoFanColumnEquiv m q = col :=
      (twoFanColumnEquiv m).apply_symm_apply col
    rw [← hcol] at hlo hhi ⊢
    rcases q with j | j
    · apply twoFanCoefficientMatrix_left_pos
      simpa [TwoFanData.coefficientHi, Fin.le_def] using hhi
    · apply twoFanCoefficientMatrix_right_pos
      simpa [TwoFanData.coefficientLo, Fin.le_def] using hlo
  entry_zero := by
    intro i col hout
    let q := (twoFanColumnEquiv m).symm col
    have hcol : twoFanColumnEquiv m q = col :=
      (twoFanColumnEquiv m).apply_symm_apply col
    rw [← hcol] at hout ⊢
    rcases q with j | j
    · apply twoFanCoefficientMatrix_left_zero
      rcases hout with hlo | hhi
      · exfalso
        simp only [TwoFanData.coefficientLo, Equiv.symm_apply_apply] at hlo
        change (i : Nat) < 0 at hlo
        omega
      · simpa [TwoFanData.coefficientHi, Fin.lt_def] using hhi
    · apply twoFanCoefficientMatrix_right_zero
      rcases hout with hlo | hhi
      · simpa [TwoFanData.coefficientLo, Fin.lt_def] using hlo
      · exfalso
        simp only [TwoFanData.coefficientHi, Equiv.symm_apply_apply] at hhi
        change 3 * m - 2 < (i : Nat) at hhi
        have hi := i.isLt
        omega
end
end ColomboGeneralK2.Odd


