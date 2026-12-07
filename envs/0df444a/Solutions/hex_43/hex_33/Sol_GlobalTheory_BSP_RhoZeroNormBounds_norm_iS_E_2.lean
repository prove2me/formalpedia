-- Prove2me | solution 2 for GlobalTheory.BSP.RhoZeroNormBounds.norm_iS_E
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:49:03.868655+00:00
-- url     : https://prove2.me/submissions/c35c92e0-b1c8-4290-b93a-55ab6386eb20

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_e4.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClosedDiscGaugeCompletionBasicPropertiesStatement
import Definitions.hex_8c.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinSeedDiscNormBounds
import Theorems.hex_fa.hex_ed.Thm_P2M_GlobalTheory_BSP_RhoZeroNormBounds____pos_8473a4795fc6
import Theorems.hex_26.hex_77.Thm_P2M_GlobalTheory_BSP_RhoZeroNormBounds____pow_31e330b87a0a
import Theorems.hex_8a.hex_a5.Thm_GlobalTheory_BSP_RhoZeroNormBounds_norm_l_mul
import Theorems.hex_de.hex_ea.Thm_GlobalTheory_BSP_RhoZeroNormBounds_norm_iS_le
import Theorems.hex_5e.hex_a4.Thm_GlobalTheory_BSP_DiscBasic_norm_l_mul
import Theorems.hex_b7.hex_6f.Thm_GlobalTheory_BSP_norm_toDisc_pow_le
import Theorems.hex_58.hex_96.Thm_GlobalTheory_T_closedDiscGaugeCompletion_basic_properties


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.RhoZeroNormBounds
variable {l : ℕ} [hl : Fact l.Prime] {K : FinExt l}
namespace GlobalTheory.BSP.RhoZeroNormBounds
theorem _root_.solution (bk : BK K) : ‖bk.iS bk.E‖ ≤ (l : ℝ)⁻¹ := by
  haveI := (GlobalTheory.T.closedDiscGaugeCompletion_basic_properties l (Ainf l) (bk.ev X) bk.ρ₀).1
  have hE : bk.E = bk.Ep.eval₂ PowerSeries.C PowerSeries.X := (Polynomial.eval₂_C_X_eq_coe).symm
  rw [hE, Polynomial.hom_eval₂, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ]
  have hinv : (0 : ℝ) ≤ (l : ℝ)⁻¹ := by positivity
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hinv fun i hi => ?_
    obtain ⟨d, hd⟩ := bk.dvd_coeff i (Finset.mem_range.1 hi)
    have e : (bk.iS.comp PowerSeries.C) (bk.Ep.coeff i) * bk.iS PowerSeries.X ^ i =
        (l : bk.DA bk.ρ₀) * bk.iS (PowerSeries.C d * PowerSeries.X ^ i) := by
      rw [hd, RingHom.comp_apply, map_mul, map_mul, map_mul, map_pow, map_natCast, map_natCast, mul_assoc]
    rw [e, norm_l_mul]
    exact mul_le_of_le_one_right hinv (norm_iS_le bk _)
  · rw [bk.monic.coeff_natDegree, map_one, one_mul, ← map_pow]
    change ‖toDisc l (bk.ev X) bk.ρ₀ (bk.ev (PowerSeries.X ^ bk.Ep.natDegree))‖ ≤ _
    rw [map_pow]
    refine (norm_toDisc_pow_le _ (ρ₀_pos bk)).trans ?_
    rw [← NNReal.coe_pow, ρ₀_pow, NNReal.coe_inv, NNReal.coe_natCast]
end GlobalTheory.BSP.RhoZeroNormBounds
