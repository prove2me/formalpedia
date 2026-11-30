-- Prove2me | solution 1 for ColomboGeneralK2.Odd.splineOn_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T01:18:14.712182+00:00
-- url     : https://prove2.me/submissions/d94f4785-a433-4e50-9e5c-be90db14d5bf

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

theorem solution {n : Nat} [NeZero n] {K : Fin n → ℝ} (hK : Monotone K)
    (i k : Nat) (y : ℝ) : 0 ≤ splineOn K i k y := by
  have hknot : Monotone (knotAt K) := by
    intro a b hab
    unfold knotAt
    split_ifs with ha hb hb
    · exact hK hab
    · exact hK (Fin.mk_le_mk.mpr (by omega))
    · exfalso; exact ha (lt_of_le_of_lt hab hb)
    · exact le_rfl
  have hsupp : ∀ k i, splineOn K i k y ≠ 0 → knotAt K i ≤ y ∧ y < knotAt K (i + k + 1) := by
    intro k
    induction k with
    | zero =>
      intro i hne
      unfold splineOn at hne
      split_ifs at hne with hy
      · exact hy
      · contradiction
    | succ k ih =>
      intro i hne
      unfold splineOn at hne
      by_cases h1 : wLK K i k y * splineOn K i k y = 0
      · rw [h1, zero_add] at hne
        have hsp : splineOn K (i + 1) k y ≠ 0 := right_ne_zero_of_mul hne
        obtain ⟨hy1, hy2⟩ := ih (i + 1) hsp
        have hki : knotAt K i ≤ knotAt K (i + 1) := hknot (Nat.le_succ i)
        rw [show (i + 1) + k + 1 = i + (k + 1) + 1 by omega] at hy2
        exact ⟨hki.trans hy1, hy2⟩
      · have hsp : splineOn K i k y ≠ 0 := right_ne_zero_of_mul h1
        obtain ⟨hy1, hy2⟩ := ih i hsp
        have hki : knotAt K (i + k + 1) ≤ knotAt K (i + k + 2) := hknot (by omega)
        exact ⟨hy1, lt_of_lt_of_le hy2 hki⟩
  induction k generalizing i with
  | zero =>
    unfold splineOn
    split_ifs <;> norm_num
  | succ k ih =>
    unfold splineOn
    have hwL : 0 ≤ wLK K i k y * splineOn K i k y := by
      by_cases h0 : splineOn K i k y = 0
      · simp [h0]
      · obtain ⟨hy1, _⟩ := hsupp k i h0
        have hden : 0 ≤ knotAt K (i + k + 1) - knotAt K i := sub_nonneg.mpr (hknot (by omega))
        have hw : 0 ≤ wLK K i k y := by
          unfold wLK
          split_ifs
          · exact le_rfl
          · exact div_nonneg (sub_nonneg.mpr hy1) hden
        exact mul_nonneg hw (ih i)
    have hwR : 0 ≤ wRK K i k y * splineOn K (i + 1) k y := by
      by_cases h0 : splineOn K (i + 1) k y = 0
      · simp [h0]
      · obtain ⟨_, hy2⟩ := hsupp k (i + 1) h0
        rw [show (i + 1) + k + 1 = i + k + 2 by omega] at hy2
        have hy2' : y ≤ knotAt K (i + k + 2) := le_of_lt hy2
        have hden : 0 ≤ knotAt K (i + k + 2) - knotAt K (i + 1) := sub_nonneg.mpr (hknot (by omega))
        have hw : 0 ≤ wRK K i k y := by
          unfold wRK
          split_ifs
          · exact le_rfl
          · exact div_nonneg (sub_nonneg.mpr hy2') hden
        exact mul_nonneg hw (ih (i + 1))
    exact add_nonneg hwL hwR
