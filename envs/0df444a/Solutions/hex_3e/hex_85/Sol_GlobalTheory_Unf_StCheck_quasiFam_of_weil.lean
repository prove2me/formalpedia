-- Prove2me | solution 1 for GlobalTheory.Unf.StCheck.quasiFam_of_weil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T21:14:04.124997+00:00
-- url     : https://prove2.me/submissions/fe87c83a-7e70-4ce8-87b1-95b6b97103a7

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_78.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeilRepresentationContinuous
import Definitions.hex_7d.hex_87.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_SymplecticAdjointInclusionZero
import Definitions.hex_1e.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_SqNormIntegralFundamentalDomainEqL2NormSq
import Definitions.hex_c7.hex_6c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LinkSimil
import Theorems.hex_a5.hex_99.Thm_GlobalTheory_Unf_StCheck_jointCont
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_91.hex_a0.Thm_GlobalTheory_BesselChar_Unip_mul
import Theorems.hex_97.hex_dd.Thm_GlobalTheory_BesselChar_mt_mul_inv
import Theorems.hex_11.hex_08.Thm_GlobalTheory_BesselChar_mt_one
import Theorems.hex_cc.hex_0c.Thm_GlobalTheory_BesselCompare_mt_one
import Theorems.hex_9b.hex_6f.Thm_GlobalTheory_Grow_ModGrowthExp_mul
import Theorems.hex_f4.hex_c0.Thm_GlobalTheory_Grow_ModGrowth_mul
import Theorems.hex_88.hex_0e.Thm_GlobalTheory_MixModel_actO_eq
import Theorems.hex_70.hex_fb.Thm_GlobalTheory_MixModel_mt_mul_inv
import Theorems.hex_ff.hex_02.Thm_GlobalTheory_MixModel_mt_one
import Theorems.hex_24.hex_c3.Thm_GlobalTheory_MixPer_Check_om_rat
import Theorems.hex_02.hex_e5.Thm_GlobalTheory_OrientedSmall_mt_mul_inv
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_65.hex_28.Thm_GlobalTheory_ThetaClosed_isThetaFunO_heisO_all
import Theorems.hex_3e.hex_f0.Thm_GlobalTheory_WeilVacMove_mt_one
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.MixModel.mt_one



set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Unf GlobalTheory.Unf.StCheck
open GlobalTheory.Size (posSp)
open GlobalTheory.IndefiniteRowSideFullHecke.SkewGramHalfModule (ofAdj)
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ}
namespace GlobalTheory.Unf.StCheck
theorem _root_.solution {S L : HSp D} {χS χL} {om : Om S L} (hom : IsWeilDatumO ψ S L χS χL om) {f : WO S L → ℂ}
    (hf : IsThetaFunO ψ S L f) {φ : GA D S → ℂ} (hφ : IsContAut S φ) :
    IsQuasiFam ψ S L fun h w => star (φ h) * om (h, 1) f w := by
  refine ⟨fun h γ w => ?_, ?_, fun γ hγ h w => ?_⟩
  · rw [(hom.om_pres _ f hf).quasi]; ring
  · exact (hφ.2.comp continuous_fst).star.mul ((jointCont D ψ S L χS χL om hom f hf).comp
      (f := fun p : GA D S × WO S L => ((p.1, (1 : GA D L)), p.2))
      ((continuous_fst.prodMk continuous_const).prodMk continuous_snd))
  · have h1 := GlobalTheory.MixPer.Check.om_rat hom hγ (one_mem _) (hom.om_pres (h, 1) f hf)
      (fun u => GlobalTheory.ThetaClosed.isThetaFunO_heisO_all hom.std (hom.om_pres (h, 1) f hf) u) (w ⬝ mt S γ)
    rw [actO_eq, mt_one, Matrix.one_mul, Matrix.mul_assoc, mt_mul_inv, Matrix.mul_one, ← Module.End.mul_apply, ← map_mul,
      Prod.mk_mul_mk, mul_one] at h1
    rw [hφ.1 γ hγ, h1]
end GlobalTheory.Unf.StCheck
