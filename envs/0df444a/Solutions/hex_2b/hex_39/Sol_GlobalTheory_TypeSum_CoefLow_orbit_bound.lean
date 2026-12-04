-- Prove2me | solution 1 for GlobalTheory.TypeSum.CoefLow.orbit_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T18:02:41.628651+00:00
-- url     : https://prove2.me/submissions/d4b06387-798c-4d38-b328-39acb1d8281d

import Mathlib
import Definitions.hex_63.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormDwLeSobNorm
import Definitions.hex_a1.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsInnerApprox
import Definitions.hex_c5.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsKFinDRep
import Definitions.hex_cb.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CasselmanWallachExtensionBanachTargetStatement
import Definitions.hex_9c.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAveragedOperatorMappingToKFiniteStatement
import Definitions.hex_6f.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoefBoundOfCasselmanWallach
import Theorems.hex_ca.hex_10.Thm_GlobalTheory_TypeSum_CoefLow_continuous_wt
import Theorems.hex_0f.hex_c3.Thm_Formalism_L2_DIV_CSD_wt_pos
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_86.hex_bb.Thm_GlobalTheory_T_exists_averaged_operator_mapping_to_KFinite
import Theorems.hex_02.hex_76.Thm_GlobalTheory_TypeSum_avgBd_sobCont
import Theorems.hex_e2.hex_8d.Thm_GlobalTheory_TypeSum_mul_mem_UJ
import Theorems.hex_9b.hex_f3.Thm_GlobalTheory_TypeSum_sigma_mul
import Theorems.hex_11.hex_28.Thm_GlobalTheory_TypeSum_sobCont_translate


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.LowTypeDetermined GlobalTheory.TypeSum
open scoped InnerProductSpace Topology ENNReal
open GlobalTheory GlobalTheory.TypeSum GlobalTheory.TypeSum.CoefLow
variable {n : ℕ} {ε : Fin n → Bool}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {σ : Mx n → (H →L[ℂ] H)}
variable [CompleteSpace H]
namespace GlobalTheory.TypeSum.CoefLow
theorem _root_.solution (h : Std ε σ) {a : H} (ha : Sm ε σ a) (ha0 : a ≠ 0) (N : ℕ) {v : H} (hv : IsKFin ε σ v) :
    ∃ C, 0 ≤ C ∧ ∀ ℓ : Forms ε σ a N, ∀ g ∈ UJset ε, ‖ℓ.1 (σ g v)‖ ≤ C * wt N g := by
  obtain ⟨T, ⟨Z, C, hZ, hZG, hC, hT⟩, rfl⟩ := GlobalTheory.T.exists_averaged_operator_mapping_to_KFinite n ε H σ h a ha0 v hv
  obtain ⟨B, hB⟩ := (hZ.bddAbove_image (continuous_wt N).continuousOn)
  refine ⟨C * |B|, by positivity, fun ℓ g hg => ?_⟩
  have := avgBd_sobCont n ε H σ h T Z C hZ hZG hC hT Unit (fun _ => ℓ.1 ∘ₗ (σ g : H →ₗ[ℂ] H)) (fun _ => a)
    (fun _ => sobCont_translate h.1 ℓ.2.1 hg) (fun _ => ha) (fun _ => h.2.2.1 _ hv) (|B| * wt N g)
    (mul_nonneg (abs_nonneg _) (wt_pos N g).le) (fun y hy => by
      rw [Fintype.sum_unique]
      change ‖ℓ.1 (σ g (σ y a))‖ ≤ _
      rw [← sigma_mul h.1 hg (hZG hy), mul_comm |B|]
      refine (ℓ.2.2 _ (mul_mem_UJ hg (hZG hy))).trans ((wt_mul_le N g y).trans ?_)
      exact mul_le_mul_of_nonneg_left ((hB ⟨y, hy, rfl⟩).trans (le_abs_self B)) (wt_pos N g).le)
  rw [Fintype.sum_unique, ← mul_assoc] at this
  exact this
end GlobalTheory.TypeSum.CoefLow
