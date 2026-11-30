-- Prove2me | solution 1 for ColomboGeneralK2.Odd.paperBSpline_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T01:47:48.530261+00:00
-- url     : https://prove2.me/submissions/633253e8-8bf1-4858-b7fd-7d627ba171e0

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
import Definitions.hex_a3.hex_58.Def_ColomboGeneralK2_OddDeBruijnSignatures
import Definitions.hex_c0.hex_b7.Def_ColomboGeneralK2_OddFiniteBSpline
set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section

theorem solution {m : Nat} (D : TwoFanData m) (hm : 3 ≤ m)
    (i : Fin (3 * m - 1)) (y : ℝ) : 0 ≤ paperBSpline D i y := by
  have _ := hm
  have hopen_mono : Monotone D.openKnot := by
    intro a b hab
    unfold TwoFanData.openKnot
    by_cases ha1 : (a : Nat) < m - 1
    · rw [dif_pos ha1]
      by_cases hb1 : (b : Nat) < m - 1
      · rw [dif_pos hb1]
      · rw [dif_neg hb1]
        by_cases hb2 : (b : Nat) < 3 * m - 1
        · rw [dif_pos hb2]
          exact le_of_lt (D.leftAnchor_lt _)
        · rw [dif_neg hb2]
          exact le_of_lt (lt_trans (D.leftAnchor_lt ⟨0, by omega⟩) (D.lt_rightAnchor _))
    · rw [dif_neg ha1]
      have hb1 : ¬ (b : Nat) < m - 1 := by
        have habv : (a : Nat) ≤ (b : Nat) := hab
        omega
      rw [dif_neg hb1]
      by_cases ha2 : (a : Nat) < 3 * m - 1
      · rw [dif_pos ha2]
        by_cases hb2 : (b : Nat) < 3 * m - 1
        · rw [dif_pos hb2]
          apply D.z_strict.monotone
          change (a : Nat) - (m - 1) ≤ (b : Nat) - (m - 1)
          have habv : (a : Nat) ≤ (b : Nat) := hab
          omega
        · rw [dif_neg hb2]
          exact le_of_lt (D.lt_rightAnchor _)
      · rw [dif_neg ha2]
        have hb2 : ¬ (b : Nat) < 3 * m - 1 := by
          have habv : (a : Nat) ≤ (b : Nat) := hab
          omega
        rw [dif_neg hb2]
  have : NeZero (4 * m - 2) := ⟨by have := D.hm; omega⟩
  have hknotAt_mono : ∀ {a b : Nat} (hab : a ≤ b),
      knotAt D.openKnot a ≤ knotAt D.openKnot b := by
    intro a b hab
    unfold knotAt
    by_cases ha : a < 4 * m - 2
    · rw [dif_pos ha]
      by_cases hb : b < 4 * m - 2
      · rw [dif_pos hb]
        exact hopen_mono hab
      · rw [dif_neg hb]
        apply hopen_mono
        change a ≤ 4 * m - 2 - 1
        omega
    · rw [dif_neg ha]
      have hb : ¬ b < 4 * m - 2 := by omega
      rw [dif_neg hb]
  have hspline_nonneg : ∀ (k i0 : Nat),
      0 ≤ splineOn D.openKnot i0 k y := by
    intro k
    induction k with
    | zero =>
        intro i0
        unfold splineOn
        split_ifs <;> norm_num
    | succ k ih =>
        intro i0
        unfold splineOn
        have hwL : 0 ≤ wLK D.openKnot i0 k y ∨ splineOn D.openKnot i0 k y = 0 := by
          unfold wLK
          by_cases hden : knotAt D.openKnot (i0 + k + 1) - knotAt D.openKnot i0 = 0
          · left; rw [if_pos hden]
          · by_cases hy : knotAt D.openKnot i0 ≤ y
            · left; rw [if_neg hden]
              have hle := hknotAt_mono (by omega : i0 ≤ i0 + k + 1)
              exact div_nonneg (sub_nonneg.mpr hy) (lt_of_le_of_ne (sub_nonneg.mpr hle) (Ne.symm hden)).le
            · right
              clear hden
              have hlt : y < knotAt D.openKnot i0 := lt_of_not_ge hy
              have hvan : ∀ (d i1 : Nat), y < knotAt D.openKnot i1 →
                  splineOn D.openKnot i1 d y = 0 := by
                intro d
                induction d with
                | zero =>
                    intro i1 hi1
                    unfold splineOn
                    rw [if_neg]
                    intro ⟨h1, _⟩
                    exact (not_le_of_gt hi1) h1
                | succ d ihd =>
                    intro i1 hi1
                    unfold splineOn
                    rw [ihd i1 hi1, mul_zero, zero_add]
                    have hi2 : y < knotAt D.openKnot (i1 + 1) :=
                      lt_of_lt_of_le hi1 (hknotAt_mono (by omega : i1 ≤ i1 + 1))
                    rw [ihd (i1 + 1) hi2, mul_zero]
              exact hvan k i0 hlt
        have hwR : 0 ≤ wRK D.openKnot i0 k y ∨ splineOn D.openKnot (i0 + 1) k y = 0 := by
          unfold wRK
          by_cases hden : knotAt D.openKnot (i0 + k + 2) - knotAt D.openKnot (i0 + 1) = 0
          · left; rw [if_pos hden]
          · by_cases hy : y ≤ knotAt D.openKnot (i0 + k + 2)
            · left; rw [if_neg hden]
              have hle := hknotAt_mono (by omega : i0 + 1 ≤ i0 + k + 2)
              exact div_nonneg (sub_nonneg.mpr hy) (lt_of_le_of_ne (sub_nonneg.mpr hle) (Ne.symm hden)).le
            · right
              clear hden
              have hlt : knotAt D.openKnot (i0 + k + 2) < y := lt_of_not_ge hy
              have hvan : ∀ (d i1 : Nat), knotAt D.openKnot (i1 + d + 1) ≤ y →
                  splineOn D.openKnot i1 d y = 0 := by
                intro d
                induction d with
                | zero =>
                    intro i1 hi1
                    unfold splineOn
                    rw [if_neg]
                    intro ⟨_, h2⟩
                    exact (not_lt_of_ge hi1) h2
                | succ d ihd =>
                    intro i1 hi1
                    unfold splineOn
                    have hi1' : knotAt D.openKnot (i1 + d + 1) ≤ y :=
                      le_trans (hknotAt_mono (by omega : i1 + d + 1 ≤ i1 + (d + 1) + 1)) hi1
                    have hi2' : knotAt D.openKnot ((i1 + 1) + d + 1) ≤ y := by
                      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hi1
                    rw [ihd i1 hi1', mul_zero, zero_add, ihd (i1 + 1) hi2', mul_zero]
              exact hvan k (i0 + 1) (by
                have hle : knotAt D.openKnot ((i0 + 1) + k + 1) ≤ knotAt D.openKnot (i0 + k + 2) :=
                  hknotAt_mono (by omega)
                exact le_trans hle (le_of_lt hlt))
        have h1 : 0 ≤ wLK D.openKnot i0 k y * splineOn D.openKnot i0 k y := by
          rcases hwL with h | h
          · exact mul_nonneg h (ih i0)
          · rw [h, mul_zero]
        have h2 : 0 ≤ wRK D.openKnot i0 k y * splineOn D.openKnot (i0 + 1) k y := by
          rcases hwR with h | h
          · exact mul_nonneg h (ih (i0 + 1))
          · rw [h, mul_zero]
        exact add_nonneg h1 h2
  unfold paperBSpline
  exact hspline_nonneg (m - 2) (i : Nat)
