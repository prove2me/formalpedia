-- Prove2me | Definitions.hex_5d.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarVectorScalingIdele
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarVectorScalingIdele
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T18:22:22.037296+00:00
-- url     : https://prove2.me/theorems/5d052bfc-eaf0-511f-ba75-54e483b67a71
-- title:
--   Haar Vector Scaling Idele
-- statement:
--   Definitions and structural lemmas for Haar Vector Scaling Idele, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HaarVectorScalingIdele.lean

import Mathlib
import Definitions.hex_5e.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabAtPair
import Definitions.hex_41.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrablePowerNormCompact
import Definitions.hex_a3.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HaarModulusOfUnitCompletionsAtPlacesEqProdNorm
import Definitions.hex_bc.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DistribHaarCharEqAddEquivAddHaarChar
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_fb.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRestrictScalarsMatrixLeftRightMulAdeleTens
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_fa.hex_e0.Thm_GlobalTheory_AutFunCompare_continuous_tensNU
import Theorems.hex_9c.hex_bb.Thm_GlobalTheory_AutFunCompare_map_tensNU_self
import Theorems.hex_ad.hex_22.Thm_GlobalTheory_AutFunCompare_map_tensNU_zero
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_f7.hex_be.Thm_GlobalTheory_Doubling_adele_ext
import Theorems.hex_33.hex_4e.Thm_GlobalTheory_Doubling_isTopologicalRing_tens
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_a7.hex_85.Thm_GlobalTheory_GaugeEx_HermMod_Scales_comp
import Theorems.hex_ab.hex_97.Thm_GlobalTheory_InertTrivial_Gen_inv_mul
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_d9.hex_d8.Thm_GlobalTheory_PlaceIdem_adele_ext
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_08.hex_6a.Thm_GlobalTheory_QNorm_NormOpen_continuous_eval
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_d3.hex_19.Thm_GlobalTheory_SplitScalar_adele_ext
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_3f.hex_a8.Thm_GlobalTheory_UpqTopology_left_inv
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
open GlobalTheory.ThK.LemF.QuotInv
noncomputable section
namespace GlobalTheory.ThK.LemF.QuotInv
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (tensNU)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem at_vec_iff {m : ℕ} {v : Pl F} {w : Fin m → AE F E} :
    At (evFin F v) w ↔ ∀ i, At (evFin F v) (w i) := by
  constructor
  · intro h i u hu
    exact congrFun (h u hu) i
  · intro h u hu
    funext i
    exact h i u hu
theorem at_liftFin (v : Pl F) (y : Fv F v ⊗[F] E) :
    At (evFin F v) (tensNU (E := E) (GlobalTheory.Doubling.inFin v) (GlobalTheory.Doubling.inFin_mul v) y) := by
  refine at_evFin_iff.2 ⟨fun w => ?_, fun w hw => ?_⟩
  · exact GlobalTheory.AutFunCompare.map_tensNU_zero (evInf F w) _ _ (fun _ => rfl) y
  · exact GlobalTheory.AutFunCompare.map_tensNU_zero (evFin F w) _ _ (evalV_singleFin_ne hw) y
theorem compFin_liftFin (v : Pl F) (y : Fv F v ⊗[F] E) :
    compFin F E v (tensNU (E := E) (GlobalTheory.Doubling.inFin v) (GlobalTheory.Doubling.inFin_mul v) y) = y :=
  GlobalTheory.AutFunCompare.map_tensNU_self (evFin F v) _ _ (evalV_singleFin_self v) y
theorem liftFin_compFin {v : Pl F} {z : AE F E} (hz : At (evFin F v) z) :
    tensNU (E := E) (GlobalTheory.Doubling.inFin v) (GlobalTheory.Doubling.inFin_mul v) (compFin F E v z) = z := by
  obtain ⟨h1, h2⟩ := at_evFin_iff.1 hz
  obtain ⟨g1, g2⟩ := at_evFin_iff.1 (at_liftFin v (compFin F E v z))
  refine GlobalTheory.Doubling.adele_ext (fun w => (g1 w).trans (h1 w).symm) fun w => ?_
  by_cases hw : w = v
  · subst hw
    exact compFin_liftFin w _
  · exact (g2 w hw).trans (h2 w hw).symm
theorem continuous_compFinV (v : Pl F) : Continuous (compFin F E v) := by
  haveI : Module.Finite F E := Module.Finite.of_restrictScalars_finite ℚ F E
  exact GlobalTheory.AutFunCompare.continuous_tensNU (E := E) (evFin F v).toLinearMap (map_mul (evFin F v))
    ((RestrictedProduct.continuous_eval v).comp continuous_snd)
theorem continuous_liftFinV (v : Pl F) :
    Continuous (tensNU (E := E) (GlobalTheory.Doubling.inFin v) (GlobalTheory.Doubling.inFin_mul v)) := by
  haveI : Module.Finite F E := Module.Finite.of_restrictScalars_finite ℚ F E
  exact GlobalTheory.AutFunCompare.continuous_tensNU _ _ (continuous_const.prodMk (continuous_singleFin v))
variable (F E) in

def vecAtEquiv (m : ℕ) (v : Pl F) : vecAt F E m (evFin F v) ≃ₜ+ (Fin m → Fv F v ⊗[F] E) where
  toFun w i := compFin F E v (w.1 i)
  invFun y := ⟨fun i => tensNU (E := E) (GlobalTheory.Doubling.inFin v) (GlobalTheory.Doubling.inFin_mul v) (y i),
    at_vec_iff.2 fun i => at_liftFin v (y i)⟩
  left_inv w := Subtype.ext (funext fun i => liftFin_compFin (at_vec_iff.1 w.2 i))
  right_inv y := funext fun i => compFin_liftFin v (y i)
  map_add' a b := funext fun i => map_add _ _ _
  continuous_toFun :=
    continuous_pi fun i => (continuous_compFinV v).comp ((continuous_apply i).comp continuous_subtype_val)
  continuous_invFun :=
    (continuous_pi fun i => (continuous_liftFinV v).comp (continuous_apply i)).subtype_mk _
def vecAtSmulCE {m : ℕ} {v : Pl F} (s : (AE F E)ˣ) : vecAt F E m (evFin F v) ≃ₜ+ vecAt F E m (evFin F v) where
  toFun := vecAtSmul (s : AE F E)
  invFun := vecAtSmul ((s⁻¹ : (AE F E)ˣ) : AE F E)
  left_inv w := Subtype.ext (show ((s⁻¹ : (AE F E)ˣ) : AE F E) • (s : AE F E) • w.1 = w.1 by
    rw [smul_smul, Units.inv_mul, one_smul])
  right_inv w := Subtype.ext (show (s : AE F E) • ((s⁻¹ : (AE F E)ˣ) : AE F E) • w.1 = w.1 by
    rw [smul_smul, Units.mul_inv, one_smul])
  map_add' := map_add _
  continuous_toFun := by
    haveI : Module.Finite F E := Module.Finite.of_restrictScalars_finite ℚ F E
    haveI : IsTopologicalRing (AE F E) := GlobalTheory.Doubling.isTopologicalRing_tens
    exact ((continuous_const_smul (s : AE F E)).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    haveI : Module.Finite F E := Module.Finite.of_restrictScalars_finite ℚ F E
    haveI : IsTopologicalRing (AE F E) := GlobalTheory.Doubling.isTopologicalRing_tens
    exact ((continuous_const_smul ((s⁻¹ : (AE F E)ˣ) : AE F E)).comp continuous_subtype_val).subtype_mk _
end GlobalTheory.ThK.LemF.QuotInv
end


