-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.loss_factor_le_rpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:42:24.335627+00:00
-- url     : https://prove2.me/submissions/c07974e0-3372-44af-ab66-8fe8b99ee409

import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_61.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BranchingAndRankConstants
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_e7.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CfgTopFalseIff
import Definitions.hex_da.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingConstruction
import Definitions.hex_f7.hex_64.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_LatticeSumBounds
import Definitions.hex_0c.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ParabolicSumAdmissibleOfParabolic
import Definitions.hex_3e.hex_0d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_AbsPointwiseMonoConstant
import Definitions.hex_64.hex_0e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyStatementOfItemsFourSeven
import Theorems.hex_3a.hex_15.Thm_Formalism_MainNotions_BridgeLemma_list_map_prod_le
import Theorems.hex_ad.hex_5c.Thm_Formalism_MainNotions_BridgeLemma_one_le_max_self_inv
import Theorems.hex_33.hex_1d.Thm_Formalism_MainNotions_BridgeLemma_max_inv_pow_le_rpow
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.Cnt MeasureTheory
open scoped ENNReal
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {k r : ℕ} (b CPT Cc C : ℝ) (m : ℕ) (z z' : Fin (2 * r + k + 1) → ℂ) (γ : MatKR k r)
    (p : Point ℂ (r + 1)) (hb : 1 ≤ b) (hm : 2 ≤ m) (hPT : 0 ≤ CPT) (hCc : 0 ≤ Cc) (hC : CPT + Cc + 6 ≤ C)
    (hG : 0 < Gf k r z z' γ) :
    b ^ (CPT * (m : ℝ) ^ 4) * (max 1 (Gf k r z z' γ)⁻¹) ^ (CPT * (m : ℝ) ^ 2) *
        (max (Gf k r z z' γ) (Gf k r z z' γ)⁻¹ *
          ((ptBlockEnds p).map fun l => (max ‖DminN z z' γ l‖ ‖DminN z z' γ l‖⁻¹) ^ (2 * (m + 4))).prod) *
        b ^ (Cc * (m : ℝ) ^ 2) ≤ lossV b C m z z' γ p := by
  set G := Gf k r z z' γ with hGdef
  set y := max G G⁻¹ with hy
  have hy1 : 1 ≤ y := one_le_max_self_inv hG
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hm2 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm1
  have hm4 : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 4 := pow_le_pow_right₀ hm1 (by norm_num)
  have hb0 : 0 < b := by linarith
  have hP := list_map_prod_le (fun l => (max ‖DminN z z' γ l‖ ‖DminN z z' γ l‖⁻¹) ^ (2 * (m + 4)))
    (fun l => (max ‖DminN z z' γ l‖ ‖DminN z z' γ l‖⁻¹) ^ (C * (m : ℝ)))
    (fun l => max_inv_pow_le_rpow _ (norm_nonneg _) m hm C (by linarith)) (ptBlockEnds p)
  have e1 : b ^ (CPT * (m : ℝ) ^ 4) * b ^ (Cc * (m : ℝ) ^ 2) ≤ b ^ (C * (m : ℝ) ^ 4) := by
    rw [← Real.rpow_add hb0]
    apply Real.rpow_le_rpow_of_exponent_le hb
    have h4 : (0 : ℝ) ≤ (m : ℝ) ^ 4 := by positivity
    nlinarith
  have e2 : (max 1 G⁻¹) ^ (CPT * (m : ℝ) ^ 2) * y ≤ y ^ (C * (m : ℝ) ^ 2) := by
    have h1 : max 1 G⁻¹ ≤ y := max_le hy1 (le_max_right _ _)
    have h2 : (max 1 G⁻¹) ^ (CPT * (m : ℝ) ^ 2) ≤ y ^ (CPT * (m : ℝ) ^ 2) :=
      Real.rpow_le_rpow (le_trans zero_le_one (le_max_left _ _)) h1 (by positivity)
    calc (max 1 G⁻¹) ^ (CPT * (m : ℝ) ^ 2) * y ≤ y ^ (CPT * (m : ℝ) ^ 2) * y :=
          mul_le_mul_of_nonneg_right h2 (by linarith)
      _ = y ^ (CPT * (m : ℝ) ^ 2 + 1) := by rw [Real.rpow_add_one (by linarith)]
      _ ≤ y ^ (C * (m : ℝ) ^ 2) := by
          apply Real.rpow_le_rpow_of_exponent_le hy1
          nlinarith
  unfold lossV
  have n1 : 0 ≤ (max 1 G⁻¹) ^ (CPT * (m : ℝ) ^ 2) * y :=
    mul_nonneg (Real.rpow_nonneg (le_trans zero_le_one (le_max_left _ _)) _) (by linarith)
  have n2 : 0 ≤ b ^ (C * (m : ℝ) ^ 4) := Real.rpow_nonneg hb0.le _
  calc _ = (b ^ (CPT * (m : ℝ) ^ 4) * b ^ (Cc * (m : ℝ) ^ 2)) * ((max 1 G⁻¹) ^ (CPT * (m : ℝ) ^ 2) * y) *
        ((ptBlockEnds p).map fun l => (max ‖DminN z z' γ l‖ ‖DminN z z' γ l‖⁻¹) ^ (2 * (m + 4))).prod := by ring
    _ ≤ b ^ (C * (m : ℝ) ^ 4) * y ^ (C * (m : ℝ) ^ 2) *
        ((ptBlockEnds p).map fun l => (max ‖DminN z z' γ l‖ ‖DminN z z' γ l‖⁻¹) ^ (C * (m : ℝ))).prod := by
      apply mul_le_mul (mul_le_mul e1 e2 n1 n2) hP.2 hP.1
      exact mul_nonneg n2 (Real.rpow_nonneg (by linarith) _)
end Formalism.MainNotions.BridgeLemma
