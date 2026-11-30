-- Prove2me | solution 1 for ColomboGeneralK2.Odd.OddDesnanotJacobi.desnanot_jacobi_border_real
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:28:31.623631+00:00
-- url     : https://prove2.me/submissions/cdb1e80a-e2bf-47b9-b342-6ff3e2165173

import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.Topology.Instances.Matrix
import Definitions.hex_88.hex_7a.Def_ColomboGeneralK2_OddTwoFanWindowDJ
import Theorems.hex_34.hex_e4.Thm_ColomboGeneralK2_OddDesnanotJacobi_desnanot_jacobi_border_field
import Theorems.hex_42.hex_05.Thm_ColomboGeneralK2_OddPlucker_frontPerm_succ
import Theorems.hex_74.hex_ea.Thm_ColomboGeneralK2_OddPlucker_frontPerm_zero
import Theorems.hex_3a.hex_6e.Thm_ColomboGeneralK2_OddPlucker_qBigJOneP_addTwo
import Theorems.hex_c9.hex_be.Thm_ColomboGeneralK2_OddPlucker_qBigJOneP_one
import Theorems.hex_18.hex_ae.Thm_ColomboGeneralK2_OddPlucker_qBigJOneP_zero
import Theorems.hex_78.hex_16.Thm_ColomboGeneralK2_OddPlucker_qRow_addTwo
import Theorems.hex_bb.hex_b7.Thm_ColomboGeneralK2_OddPlucker_qRow_one
import Theorems.hex_89.hex_57.Thm_ColomboGeneralK2_OddPlucker_qRow_zero
import Theorems.hex_e6.hex_51.Thm_ColomboGeneralK2_Odd_FanMinorWindow_fanRows_val
import Theorems.hex_40.hex_c7.Thm_ColomboGeneralK2_Odd_FanMinorWindow_firstLeft_val
import Theorems.hex_5a.hex_36.Thm_ColomboGeneralK2_Odd_FanMinorWindow_lastRight_val
import Theorems.hex_0b.hex_cc.Thm_ColomboGeneralK2_Odd_FanMinorWindow_q_eq
import Theorems.hex_68.hex_42.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_gapSlot
import Theorems.hex_f5.hex_98.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_succAbove
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.fanRows_val
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.firstLeft_val
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.lastRight_val
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.q_eq
attribute [local simp] ColomboGeneralK2.Odd.insertGapOrderEmb_apply_gapSlot
attribute [local simp] ColomboGeneralK2.Odd.insertGapOrderEmb_apply_succAbove
attribute [local simp] ColomboGeneralK2.OddPlucker.frontPerm_succ
attribute [local simp] ColomboGeneralK2.OddPlucker.frontPerm_zero
attribute [local simp] ColomboGeneralK2.OddPlucker.qBigJOneP_addTwo
attribute [local simp] ColomboGeneralK2.OddPlucker.qBigJOneP_one
attribute [local simp] ColomboGeneralK2.OddPlucker.qBigJOneP_zero
attribute [local simp] ColomboGeneralK2.OddPlucker.qRow_addTwo
attribute [local simp] ColomboGeneralK2.OddPlucker.qRow_one
attribute [local simp] ColomboGeneralK2.OddPlucker.qRow_zero



set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open Matrix Polynomial
open ColomboGeneralK2.OddDesnanotJacobi
open ColomboGeneralK2.OddPlucker
open ColomboGeneralK2.Odd.OddDesnanotJacobi
namespace ColomboGeneralK2.Odd.OddDesnanotJacobi
theorem _root_.solution {n : Nat}
    (A : Matrix (Fin 2) (Fin 2) ℝ)
    (B : Matrix (Fin 2) (Fin n) ℝ)
    (C : Matrix (Fin n) (Fin 2) ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) :
    (Matrix.fromBlocks A B C D).det * D.det =
      (border (A 0 0) (B 0) (fun i ↦ C i 0) D).det *
          (border (A 1 1) (B 1) (fun i ↦ C i 1) D).det -
        (border (A 0 1) (B 0) (fun i ↦ C i 1) D).det *
          (border (A 1 0) (B 1) (fun i ↦ C i 0) D).det := by
  let P : ℝ[X] :=
    (Polynomial.X : ℝ[X]) • (1 : Matrix (Fin n) (Fin n) ℝ[X]) +
      D.map Polynomial.C |>.det
  have hP : P ≠ 0 := by
    intro hzero
    have hlead := Polynomial.leadingCoeff_det_X_one_add_C D
    change P.leadingCoeff = 1 at hlead
    rw [hzero] at hlead
    simp at hlead
  let ε : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hε : Filter.Tendsto ε Filter.atTop (nhds 0) := by
    simpa only [ε] using
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Filter.Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1))
          Filter.atTop (nhds 0))
  have hεinj : Function.Injective ε := by
    intro k l hkl
    dsimp only [ε] at hkl
    have hcast : (k : ℝ) = (l : ℝ) := by
      have hden := eq_of_one_div_eq_one_div hkl
      linarith
    exact_mod_cast hcast
  have hnonroot : ∀ᶠ k in Filter.atTop, ¬ P.IsRoot (ε k) := by
    have hcof : ∀ᶠ t : ℝ in Filter.cofinite, ¬ P.IsRoot t :=
      Polynomial.eventually_cofinite_not_isRoot hP
    exact (by
      rw [← Nat.cofinite_eq_atTop]
      exact hεinj.tendsto_cofinite.eventually hcof)
  let Dε : ℕ → Matrix (Fin n) (Fin n) ℝ :=
    fun k ↦ D + ε k • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hdetDε : ∀ᶠ k in Filter.atTop, (Dε k).det ≠ 0 := by
    filter_upwards [hnonroot] with k hk
    intro hdet
    apply hk
    rw [Polynomial.IsRoot.def]
    change (Polynomial.evalRingHom (ε k)) P = 0
    have heval : (Polynomial.evalRingHom (ε k)) P = (Dε k).det := by
      dsimp only [P, Dε]
      change (Polynomial.evalRingHom (ε k))
          ((Polynomial.X : ℝ[X]) • (1 : Matrix (Fin n) (Fin n) ℝ[X]) +
            D.map Polynomial.C |>.det) = _
      rw [RingHom.map_det]
      congr 1
      ext i j
      by_cases hij : i = j
      · subst j
        simp [add_comm]
      · simp [hij]
    exact heval.trans hdet
  let lhs : Matrix (Fin n) (Fin n) ℝ → ℝ := fun E ↦
    (Matrix.fromBlocks A B C E).det * E.det
  let rhs : Matrix (Fin n) (Fin n) ℝ → ℝ := fun E ↦
    (border (A 0 0) (B 0) (fun i ↦ C i 0) E).det *
        (border (A 1 1) (B 1) (fun i ↦ C i 1) E).det -
      (border (A 0 1) (B 0) (fun i ↦ C i 1) E).det *
        (border (A 1 0) (B 1) (fun i ↦ C i 0) E).det
  have heq : ∀ᶠ k in Filter.atTop, lhs (Dε k) = rhs (Dε k) := by
    filter_upwards [hdetDε] with k hk
    exact ColomboGeneralK2.OddDesnanotJacobi.desnanot_jacobi_border_field
      A B C (Dε k) hk
  have hDε : Filter.Tendsto Dε Filter.atTop (nhds D) := by
    change Filter.Tendsto
      (fun k i j ↦ (D + ε k • (1 : Matrix (Fin n) (Fin n) ℝ)) i j)
      Filter.atTop (nhds (fun i j ↦ D i j))
    rw [tendsto_pi_nhds]
    intro i
    rw [tendsto_pi_nhds]
    intro j
    by_cases hij : i = j
    · subst j
      simpa [Matrix.one_apply] using tendsto_const_nhds.add hε
    · simp [hij]
  have hlhs : Filter.Tendsto (fun k ↦ lhs (Dε k)) Filter.atTop (nhds (lhs D)) := by
    apply (show Continuous lhs by
      dsimp only [lhs]
      simp only [Matrix.det_apply]
      fun_prop).continuousAt.tendsto.comp hDε
  have hrhs : Filter.Tendsto (fun k ↦ rhs (Dε k)) Filter.atTop (nhds (rhs D)) := by
    apply (show Continuous rhs by
      dsimp only [rhs, border]
      simp only [Matrix.det_apply]
      fun_prop).continuousAt.tendsto.comp hDε
  have hlhs' : Filter.Tendsto (fun k ↦ rhs (Dε k)) Filter.atTop (nhds (lhs D)) :=
    hlhs.congr' heq
  exact tendsto_nhds_unique hlhs' hrhs
end ColomboGeneralK2.Odd.OddDesnanotJacobi
