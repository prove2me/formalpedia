-- Prove2me | solution 1 for GlobalTheory.UnipConj.LineModulus.addEquivAddHaarChar_imLine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:26:06.883413+00:00
-- url     : https://prove2.me/submissions/642a60c6-eb9b-4071-a49e-2b9bd3603193

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_92.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemImLine
import Definitions.hex_bc.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DistribHaarCharEqAddEquivAddHaarChar
import Definitions.hex_36.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModulusOfNormEqAbs
import Definitions.hex_fb.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRestrictScalarsMatrixLeftRightMulAdeleTens
import Definitions.hex_58.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCoordinatesInverse
import Definitions.hex_08.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImaginaryLineMeasureScaling
import Theorems.hex_25.hex_22.Thm_GlobalTheory_UnipConj_LineModulus_cA_eq_sigR
import Theorems.hex_e2.hex_2d.Thm_GlobalTheory_UnipConj_LineModulus_lineEquiv_apply
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_cd.hex_08.Thm_GlobalTheory_Doubling_algebraMap_norm_eq
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_e2.hex_d2.Thm_GlobalTheory_ModuAdele_modu_norm_eq_absE
import Theorems.hex_ad.hex_96.Thm_GlobalTheory_ModuLR_addEquivAddHaarChar_transport
import Theorems.hex_36.hex_c1.Thm_GlobalTheory_ModuNorm_distribHaarChar_eq_addEquivAddHaarChar
import Theorems.hex_36.hex_5e.Thm_GlobalTheory_ModuNorm_modu_norm_eq_absE
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
namespace GlobalTheory.UnipConj.LineModulus
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ →
    ∀ (l : (AE F E)ˣ) [IsTopologicalAddGroup (GlobalTheory.UnipConj.imLine σ)] [LocallyCompactSpace (GlobalTheory.UnipConj.imLine σ)]
    [MeasurableSpace (GlobalTheory.UnipConj.imLine σ)] [BorelSpace (GlobalTheory.UnipConj.imLine σ)]
    (Bl : GlobalTheory.UnipConj.imLine σ ≃ₜ+ GlobalTheory.UnipConj.imLine σ),
    (∀ t, (Bl t : AE F E) = l.1 * cA σ l.1 * t) → addEquivAddHaarChar Bl = absE F E l := by
  intro F E _ _ _ _ _ σ h l _ _ _ _ Bl hBl
  letI : MeasurableSpace (AF F) := borel _
  haveI : BorelSpace (AF F) := ⟨rfl⟩
  set u : (AF F)ˣ := Units.map (Algebra.norm (AF F) : AE F E →* AF F) l
  have hB : Bl = ((lineEquiv h).symm.trans (GlobalTheory.ModuNorm.mulUnitCE u)).trans (lineEquiv h) := by
    ext t
    obtain ⟨s, rfl⟩ : ∃ s, lineEquiv h s = t := ⟨(lineEquiv h).symm t, (lineEquiv h).apply_symm_apply t⟩
    have e1 : (((lineEquiv h).symm.trans (GlobalTheory.ModuNorm.mulUnitCE u)).trans (lineEquiv h)) (lineEquiv h s) =
        lineEquiv h (u.1 * s) := by
      change lineEquiv h (GlobalTheory.ModuNorm.mulUnitCE u ((lineEquiv h).symm (lineEquiv h s))) = _
      rw [ContinuousAddEquiv.symm_apply_apply]
      rfl
    rw [e1, hBl, lineEquiv_apply, lineEquiv_apply, cA_eq_sigR, ← GlobalTheory.Doubling.algebraMap_norm_eq h,
      ← Algebra.smul_def, smul_smul]
    rfl
  rw [hB, GlobalTheory.ModuLR.addEquivAddHaarChar_transport, ← GlobalTheory.ModuNorm.distribHaarChar_eq_addEquivAddHaarChar]
  exact GlobalTheory.ModuAdele.modu_norm_eq_absE F E l
end GlobalTheory.UnipConj.LineModulus
