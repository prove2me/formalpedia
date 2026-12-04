-- Prove2me | solution 1 for GlobalTheory.BSP.DiscSer.norm_aPre_le_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T14:13:45.805248+00:00
-- url     : https://prove2.me/submissions/5c03beed-78ca-4724-8e6a-8cef1ac67222

import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaussNormCoeffWittDisc
import Theorems.hex_c4.hex_ee.Thm_GlobalTheory_BSP_DiscSer_phi_alg
import Theorems.hex_ef.hex_90.Thm_GlobalTheory_BSP_DiscSer_phi_inv
import Theorems.hex_2f.hex_4d.Thm_GlobalTheory_BSP_DiscSer_aPre_apply
import Theorems.hex_ca.hex_c9.Thm_GlobalTheory_BSP_DiscSer_norm_W_mono
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.DiscSer
variable (l : ℕ) {W : Type} [CommRing W] (ρ : ℝ≥0)
namespace GlobalTheory.BSP.DiscSer
theorem _root_.solution (hl : 0 < l) (y : PreDisc l (X : W⟦X⟧) ρ) :
    ∃ C : ℝ, ∀ n, ‖aPre l ρ n y‖ ≤ C := by
  obtain ⟨c, s, hs⟩ := IsLocalization.Away.surj (l : W⟦X⟧) y
  have hy : y = algebraMap _ _ s * IsLocalization.Away.invSelf (S := PreDisc l (X : W⟦X⟧) ρ) (l : W⟦X⟧) ^ c := by
    rw [← hs, mul_assoc, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, mul_one]
  refine ⟨(l : ℝ) ^ c / (l : ℝ) ^ 0, fun n => ?_⟩
  rw [hy, aPre_apply, map_mul, phi_alg, map_pow, phi_inv, ← map_pow, coeff_mul_C, coeff_map]
  refine (norm_mul_le _ _).trans ((mul_le_mul (norm_algebraMap_le (l := l) (u := (0 : W)) (ρ := 1) _)
    le_rfl (norm_nonneg _) zero_le_one).trans ?_)
  rw [one_mul]
  have := norm_W_mono (W := W) l hl 0 c
  rwa [pow_zero, map_one, one_mul] at this
end GlobalTheory.BSP.DiscSer
