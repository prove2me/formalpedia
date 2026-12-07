-- Prove2me | solution 1 for GlobalTheory.PlaneSmallTransl.gram_rows
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:11:47.656488+00:00
-- url     : https://prove2.me/submissions/05f89965-fb58-4d3d-9639-dcfe0dd24d9e

import Mathlib
import Definitions.hex_ff.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeIntZero
import Definitions.hex_be.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarOIsAddHaar
import Definitions.hex_c6.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodModelEigenContinuous
import Definitions.hex_cb.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrdQ
import Definitions.hex_26.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLocalLiftSurjective
import Definitions.hex_83.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeBTripleHypothesisFormStatement
import Definitions.hex_96.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeBTripleFourthForm
import Theorems.hex_b3.hex_4c.Thm_GlobalTheory_PlaneSmallTransl_gram_entry
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_a7.hex_85.Thm_GlobalTheory_GaugeEx_HermMod_Scales_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5c.hex_cb.Thm_GlobalTheory_IsoCoord_form_swap
import Theorems.hex_bb.hex_7e.Thm_GlobalTheory_IsoCoord_gram_form
import Theorems.hex_3d.hex_43.Thm_GlobalTheory_IsoCoord_orth_col
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_b9.hex_25.Thm_GlobalTheory_PlaneBasisInv_form_swap
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_3c.hex_17.Thm_GlobalTheory_SplitUnitary_form_swap
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_ee.hex_26.Thm_GlobalTheory_VolHeckeCompare_gram_entry
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ConeSoB GlobalTheory.StdPairLoc
open scoped Matrix GlobalTheory.VacAny
attribute [local instance] GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.measFv GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.borelFv
noncomputable section
open GlobalTheory GlobalTheory.PlaneSmallTransl
open Matrix GlobalTheory.IsoCoord GlobalTheory.PlaneBasis
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {v : Pl F}
namespace GlobalTheory.PlaneSmallTransl
theorem _root_.solution {B : Base F E} (hcm : IsCMExt F E σ) {n n₁ : ℕ} {H : Plane E n n₁} {Y : Spc F E n} {Y₁ : Spc F E n₁}
    {i₀ i₁ : ℕ} (hH : H.IsAdapted σ B Y Y₁ i₀ i₁) (ε : E) (hε : ε ≠ 0) (hJ : ∀ i j, σ (Y.J j i) = ε * Y.J i j)
    (t : E →ₐ[F] Fv F v) (C : Matrix (Fin n) (Fin n) (Fv F v)) (i : Fin n) :
    ((∀ r, C r i = t (H.x r)) → (Cᵀ * Y.J.map t * H.ι.map (t.comp σ)) i = 0) ∧
    ((∀ r, C r i = t (H.y r)) → (Cᵀ * Y.J.map t * H.ι.map (t.comp σ)) i = 0) ∧
    ∀ k, (∀ r, C r i = t (H.ι r k)) → (Cᵀ * Y.J.map t * H.ι.map (t.comp σ)) i = Y₁.J.map t k := by
  refine ⟨fun h => funext fun k => ?_, fun h => funext fun k => ?_, fun k h => funext fun l => ?_⟩
  · have := form_swap hcm ε hJ (fun r => H.ι r k) H.x
    rw [(orth_col hH k).1, map_zero] at this
    rw [gram_entry t _ _ _ i k H.x h, (mul_eq_zero.1 this.symm).resolve_left hε, map_zero, Pi.zero_apply]
  · have := form_swap hcm ε hJ (fun r => H.ι r k) H.y
    rw [(orth_col hH k).2, map_zero] at this
    rw [gram_entry t _ _ _ i k H.y h, (mul_eq_zero.1 this.symm).resolve_left hε, map_zero, Pi.zero_apply]
  · rw [gram_entry t _ _ _ i l (fun r => H.ι r k) h, gram_form, hH.gram]
    rfl
end GlobalTheory.PlaneSmallTransl
