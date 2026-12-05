-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CFin.Ratio.wt_zero
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:21:58.4227+00:00
-- url     : https://prove2.me/submissions/e808e483-dde8-4418-8b47-c5cb14e6b045

import Mathlib
import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
import Definitions.hex_3e.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StabUpTo
import Definitions.hex_a4.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DeepConeWeightRatioBound
import Theorems.hex_49.hex_3c.Thm_GlobalTheory_CompanionTheory_CFin_Ratio_one_le_bnd
import Theorems.hex_85.hex_e8.Thm_GlobalTheory_CompanionTheory_CFin_Ratio_t_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.CompanionTheory.CFin
open Formalism.UG (cT)
open GlobalTheory.Orb (archMat)
open scoped TensorProduct NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CFin GlobalTheory.CompanionTheory.CFin.Ratio
variable {r : ℕ} {c t₁ : ℝ} {t : Fin r → ℝ}
theorem solution (hc : 0 < c) (ht1 : 1 ≤ t₁) (ht : t ∈ cone r c) (m : ℕ) (u : Idx r m)
    (hu : lev m (deep t₁ t) u = 0) :
    (bnd r c t₁)⁻¹ ≤ wt m t u ∧ wt m t u ≤ bnd r c t₁ := by
  have hB := one_le_bnd (r := r) hc ht1
  have hB0 : 0 < bnd r c t₁ := lt_of_lt_of_le one_pos hB
  rcases u with i | k | i
  · simp only [lev] at hu
    obtain ⟨h1, h2⟩ := t_zero hc ht1 ht (i := i) (by linarith)
    show (bnd r c t₁)⁻¹ ≤ t i ∧ t i ≤ bnd r c t₁
    refine ⟨?_, h1⟩
    rw [inv_le_iff_one_le_mul₀' hB0]; exact h2
  · show (bnd r c t₁)⁻¹ ≤ 1 ∧ 1 ≤ bnd r c t₁
    exact ⟨inv_le_one_of_one_le₀ hB, hB⟩
  · simp only [lev] at hu
    obtain ⟨h1, h2⟩ := t_zero hc ht1 ht (i := i) (by linarith)
    have hti := ht.1 i
    show (bnd r c t₁)⁻¹ ≤ (t i)⁻¹ ∧ (t i)⁻¹ ≤ bnd r c t₁
    constructor
    · exact inv_anti₀ hti h1
    · rw [inv_le_iff_one_le_mul₀' hti, mul_comm]; exact h2
