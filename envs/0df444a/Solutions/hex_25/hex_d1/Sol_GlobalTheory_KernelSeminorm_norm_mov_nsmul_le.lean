-- Prove2me | solution 1 for GlobalTheory.KernelSeminorm.norm_mov_nsmul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T15:30:06.673026+00:00
-- url     : https://prove2.me/submissions/8f71d037-154c-41b8-8e75-706816a3e51c

import Mathlib
import Definitions.hex_03.hex_8a.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaKernelGrowth
import Definitions.hex_97.hex_d5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HermitianSymplecticScalars
import Definitions.hex_5c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LintegralCompactLe
import Definitions.hex_74.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsModGrowthExpLeNormInfPow
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModerateGrowthOfHasCompactSupport
import Definitions.hex_b2.hex_82.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaGrowthOfThetaSquareIntegrable
import Theorems.hex_8b.hex_4e.Thm_GlobalTheory_KernelSeminorm_norm_mov_le_normInf
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_ab.hex_bc.Thm_GlobalTheory_AdelicU_height_inv
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain
open scoped Topology Pointwise ENNReal NNReal TensorProduct
open GlobalTheory GlobalTheory.KernelSeminorm
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open GlobalTheory.FockCompare GlobalTheory.OrientedHeis GlobalTheory.ThetaGrowth GlobalTheory.Grow GlobalTheory.Size
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {θ : InfFam D} {σ : (D.what₂.Tau → ℂ) →+ Formalism.L2.Theta.AE D} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
variable {μ : Measure (WO S T)} {𝓕 : Set (WO S T)}
namespace GlobalTheory.KernelSeminorm
theorem _root_.solution {CS CT m κ : ℝ} (hCS : ∀ g : GA D S, normInf θ S g ≤ CS * height S g)
    (hCT : ∀ h : GA D T, normInf θ T h ≤ CT * height T h) (g : GA D S) (h : GA D T) {n : ℕ}
    (hn : (n : ℝ) ≤ m * (height S g * height T h)) {u : RW T S} (hu : ‖u‖ ≤ κ) :
    ‖mov θ g⁻¹ h⁻¹ (n • u)‖ ≤ ‖CT‖ * (m * κ) * ‖CS‖ * (height S g * height T h) ^ 2 := by
  refine (norm_mov_le_normInf _ _ _).trans ?_
  have a1 : normInf θ T h⁻¹ ≤ ‖CT‖ * height T h :=
    (hCT h⁻¹).trans (by rw [height_inv]; exact mul_le_mul_of_nonneg_right (le_abs_self _) (height_pos T h).le)
  have a2 : normInf θ S g⁻¹⁻¹ ≤ ‖CS‖ * height S g :=
    (hCS _).trans (by rw [inv_inv]; exact mul_le_mul_of_nonneg_right (le_abs_self _) (height_pos S g).le)
  have a3 : ‖n • u‖ ≤ m * (height S g * height T h) * κ :=
    norm_nsmul_le.trans (mul_le_mul hn hu (norm_nonneg _) (n.cast_nonneg.trans hn))
  have a4 : 0 ≤ normInf θ S g⁻¹⁻¹ := by unfold normInf; positivity
  have a5 : 0 ≤ ‖CT‖ * height T h := mul_nonneg (norm_nonneg _) (height_pos T h).le
  refine (mul_le_mul (mul_le_mul a1 a3 (norm_nonneg _) a5) a2 a4 (mul_nonneg a5 ((norm_nonneg _).trans a3))).trans_eq ?_
  ring
end GlobalTheory.KernelSeminorm
