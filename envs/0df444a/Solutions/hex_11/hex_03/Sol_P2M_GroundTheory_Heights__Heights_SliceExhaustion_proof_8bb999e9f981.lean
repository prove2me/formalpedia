-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SliceExhaustion_proof_8bb999e9f981
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:45:54.556288+00:00
-- url     : https://prove2.me/submissions/e970f5e4-0ca4-46b6-bbe7-84a23f5a854e

import Mathlib
import Definitions.hex_49.hex_70.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceExhaustion
import Definitions.hex_44.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceIdeal
import Definitions.hex_7b.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceComponents
import Definitions.hex_0c.hex_16.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceMassFinite
import Definitions.hex_5f.hex_38.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceLelongError
import Definitions.hex_91.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffDominated
import Definitions.hex_30.hex_70.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceImmersiveGeneral
import Definitions.hex_5f.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceExhaustion
import Theorems.hex_a7.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_SliceExhaustion_varInt_tendsto_sliceCut_ffab4ca9fed2
import Theorems.hex_db.hex_99.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_dim_component_linForm_8c41886dbd0e
import Theorems.hex_2b.hex_c0.Thm_P2M_GroundTheory_Heights__Heights_SliceCut_contDiff_7cec4fd39f55
import Theorems.hex_80.hex_69.Thm_P2M_GroundTheory_Heights__Heights_SliceCut_hasCompactSupport_bc9ece2fd11b
import Theorems.hex_14.hex_23.Thm_P2M_GroundTheory_Heights__Heights_SliceCut_mem_Icc_57a0d0358e0c
import Theorems.hex_70.hex_e8.Thm_P2M_GroundTheory_Heights__Heights_SliceCut_tendsto_one_799890543335
import Theorems.hex_51.hex_23.Thm_P2M_GroundTheory_Heights__Heights_smoothNear_log_dualNorm_slice_70443648dabb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial Filter Topology Matrix ComplexSets
open scoped ContDiff
namespace GroundTheory.Heights₂.Heights
namespace SliceExhaustion
theorem _root_.solution (hI : SliceIdeal.Statement) (hC : SliceComponents.Statement)
    (hM : SliceMassFinite.Statement) (hE : SliceLelongError.Statement) : SliceExhaustion.Statement := by
  intro n e h J F u ℓ hJ hF hu hℓ hℓW
  obtain ⟨hprime, hdim, huJ⟩ := hI n (e + 1) J F ℓ hJ hF hℓ
  obtain ⟨-, himg, -⟩ := hC n J u ℓ hJ hℓW
  have hmem1 : ∀ K : Ideal (MvPolynomial (Fin n) ℂ), linForm ℓ - 1 ∈ K ⊔ Ideal.span {linForm ℓ - 1} :=
    fun _ => Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
  refine ⟨sliceCut h, SliceCut.contDiff h, SliceCut.hasCompactSupport h, SliceCut.mem_Icc h,
    SliceCut.tendsto_one h,
    SliceExhaustion.varInt_tendsto_sliceCut h _ ℓ hM hprime (hmem1 J) hdim
      (smoothNear_log_dualNorm_slice h J ℓ), fun W hW => ?_, hE n e h J F u ℓ hJ hF hu hℓ hℓW⟩
  have hmin : W ⊔ Ideal.span {linForm ℓ - 1} ∈
      (J ⊔ Ideal.span {linForm ℓ - 1} ⊔ Ideal.span {linForm u}).minimalPrimes := by
    rw [← himg]
    exact Set.mem_image_of_mem _ (Finset.mem_coe.mpr hW)
  exact SliceExhaustion.varInt_tendsto_sliceCut h _ ℓ hM hmin.1.1 (hmem1 W)
    (IndefiniteRowSideFullHecke.ComplexSets.dim_component_linForm hprime hdim (huJ u hu) hmin)
    (smoothNear_log_dualNorm_slice h W ℓ)
end SliceExhaustion
end GroundTheory.Heights₂.Heights
