-- Prove2me | solution 1 for N4Code.linear_opt_residue0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:53:13.925447+00:00
-- url     : https://prove2.me/submissions/cd8dfa5b-46ae-4dab-b06f-e2be096ce4e0

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_4d.hex_2b.Thm_N4Code_universalStrictBetter_of_eq_left
import Theorems.hex_5f.hex_89.Thm_N4Code_linear_equiv_linearCode
import Theorems.hex_ff.hex_69.Thm_N4Code_r0_ideals_equal
import Theorems.hex_0b.hex_5e.Thm_N4Code_isLinear_linCode
import Theorems.hex_cd.hex_32.Thm_N4Code_count_linCode_3
import Theorems.hex_30.hex_f1.Thm_N4Code_count_linCode_5
import Theorems.hex_33.hex_51.Thm_N4Code_count_linCode_6
import Theorems.hex_e9.hex_99.Thm_N4Code_not_all_odd_ideal_r0a
import Theorems.hex_45.hex_23.Thm_N4Code_not_all_odd_ideal_r0b
import Theorems.hex_6a.hex_99.Thm_N4Code_linear_opt_r0_triple
import Theorems.hex_91.hex_29.Thm_N4Code_residue_zero_column_dominated
import Theorems.hex_88.hex_35.Thm_N4Code_equivalent_symm
import Theorems.hex_38.hex_f7.Thm_N4Code_equivalent_trans
import Theorems.hex_c4.hex_b8.Thm_N4Code_universalEqual_of_equivalent


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution {k : ℕ} (hk : k ≥ 2) :
    (∀ D : Code (k + 1 + k + (k - 1)), IsLinear D →
        ¬ Equivalent (linCode (k + 1) (k + 1) (k - 2) (by omega)) D →
        ¬ Equivalent (linCode (k + 1) k (k - 1) (by omega)) D →
          UniversalStrictBetter (linCode (k + 1) (k + 1) (k - 2) (by omega)) D) ∧
      (∀ D : Code (k + 1 + k + (k - 1)), IsLinear D →
        ¬ Equivalent (linCode (k + 1) (k + 1) (k - 2) (by omega)) D →
        ¬ Equivalent (linCode (k + 1) k (k - 1) (by omega)) D →
          UniversalStrictBetter (linCode (k + 1) k (k - 1) (by omega)) D) := by
  have hmain : ∀ D : Code (k + 1 + k + (k - 1)), IsLinear D →
      ¬ Equivalent (linCode (k + 1) (k + 1) (k - 2) (by omega)) D →
      ¬ Equivalent (linCode (k + 1) k (k - 1) (by omega)) D →
        UniversalStrictBetter (linCode (k + 1) (k + 1) (k - 2) (by omega)) D ∧
        UniversalStrictBetter (linCode (k + 1) k (k - 1) (by omega)) D := by
    intro D hlin hne1 hne2
    let I1 : Code (k + 1 + k + (k - 1)) := linCode (k + 1) (k + 1) (k - 2) (by omega)
    let I2 : Code (k + 1 + k + (k - 1)) := linCode (k + 1) k (k - 1) (by omega)
    have hEqI : UniversalEqual I1 I2 := r0_ideals_equal hk rfl (by omega) (by omega)
    have hlinI1 : IsLinear I1 := by
      exact isLinear_linCode (a := k + 1) (b := k + 1) (c := k - 2) (by omega) (by omega) (by omega)
    have hlinI2 : IsLinear I2 := by
      exact isLinear_linCode (a := k + 1) (b := k) (c := k - 1) (by omega) (by omega) (by omega)
    have hnot1 : ¬ (Odd (count I1 3) ∧ Odd (count I1 5) ∧ Odd (count I1 6)) := by
      have h3 : count I1 3 = k + 1 := by
        simpa [I1] using (count_linCode_3 (a := k + 1) (b := k + 1) (c := k - 2) (by omega))
      have h5 : count I1 5 = k + 1 := by
        simpa [I1] using (count_linCode_5 (a := k + 1) (b := k + 1) (c := k - 2) (by omega))
      have h6 : count I1 6 = k - 2 := by
        simpa [I1] using (count_linCode_6 (a := k + 1) (b := k + 1) (c := k - 2) (by omega))
      rintro ⟨o3, o5, o6⟩
      have hn3 : Odd (k + 1) := by simpa [h3] using o3
      have hn5 : Odd (k + 1) := by simpa [h5] using o5
      have hn6 : Odd (k - 2) := by simpa [h6] using o6
      exact not_all_odd_ideal_r0a hk ⟨hn3, hn5, hn6⟩
    have hnot2 : ¬ (Odd (count I2 3) ∧ Odd (count I2 5) ∧ Odd (count I2 6)) := by
      have h3 : count I2 3 = k + 1 := by
        simpa [I2] using (count_linCode_3 (a := k + 1) (b := k) (c := k - 1) (by omega))
      have h5 : count I2 5 = k := by
        simpa [I2] using (count_linCode_5 (a := k + 1) (b := k) (c := k - 1) (by omega))
      have h6 : count I2 6 = k - 1 := by
        simpa [I2] using (count_linCode_6 (a := k + 1) (b := k) (c := k - 1) (by omega))
      rintro ⟨o3, o5, o6⟩
      have hn3 : Odd (k + 1) := by simpa [h3] using o3
      have hn5 : Odd k := by simpa [h5] using o5
      have hn6 : Odd (k - 1) := by simpa [h6] using o6
      exact not_all_odd_ideal_r0b hk ⟨hn3, hn5, hn6⟩
    by_cases hz : count D 0 = 0
    · -- no zero columns: normalize to the canonical counts
      have hEq : Equivalent D
          (linCode (count D 3) (count D 5) (count D 6) (linear_count_sum_eq D hlin hz)) := by
        simpa [linCode] using (linear_equiv_linearCode D hlin hz)
      have hCastI1 : I1 = linCode (k + 1) (k + 1) (k - 2) (by omega) := by dsimp [I1]
      have hCastI2 : I2 = linCode (k + 1) k (k - 1) (by omega) := by dsimp [I2]
      have hneC1 : ¬ Equivalent I1
          (linCode (count D 3) (count D 5) (count D 6) (linear_count_sum_eq D hlin hz)) := by
        intro hc
        have hc' : Equivalent (linCode (k + 1) (k + 1) (k - 2) (by omega))
            (linCode (count D 3) (count D 5) (count D 6) (linear_count_sum_eq D hlin hz)) := by
          rw [← hCastI1]
          exact hc
        exact hne1 (equivalent_trans hc' (equivalent_symm hEq))
      have hneC2 : ¬ Equivalent I2
          (linCode (count D 3) (count D 5) (count D 6) (linear_count_sum_eq D hlin hz)) := by
        intro hc
        have hc' : Equivalent (linCode (k + 1) k (k - 1) (by omega))
            (linCode (count D 3) (count D 5) (count D 6) (linear_count_sum_eq D hlin hz)) := by
          rw [← hCastI2]
          exact hc
        exact hne2 (equivalent_trans hc' (equivalent_symm hEq))
      have hDom := linear_opt_r0_triple hk rfl (count D 3) (count D 5) (count D 6)
        (linear_count_sum_eq D hlin hz) hneC1 hneC2
      have hDom1 : UniversalStrictBetter I1 D :=
        universalStrictBetter_of_eq_left hDom.1
          (universalEqual_of_equivalent D (linCode (count D 3) (count D 5) (count D 6) (linear_count_sum_eq D hlin hz)) hEq)
      have hDom2 : UniversalStrictBetter I2 D :=
        universalStrictBetter_of_eq_left hDom.2
          (universalEqual_of_equivalent D (linCode (count D 3) (count D 5) (count D 6) (linear_count_sum_eq D hlin hz)) hEq)
      exact ⟨hDom1, hDom2⟩
    · -- zero columns: reduce to a zero-column-free code first
      have hz1 : count D 0 ≥ 1 := by omega
      exact residue_zero_column_dominated (I1 := I1) (I2 := I2) hlinI1 hlinI2 hEqI hnot1 hnot2
        (linear_opt_r0_triple hk rfl) hlin hz1 hne1 hne2
  constructor
  · intro D hlin hne1 hne2
    exact (hmain D hlin hne1 hne2).1
  · intro D hlin hne1 hne2
    exact (hmain D hlin hne1 hne2).2
end N4Code
