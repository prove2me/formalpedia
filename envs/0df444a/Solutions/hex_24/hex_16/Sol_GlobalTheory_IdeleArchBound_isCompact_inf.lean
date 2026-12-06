-- Prove2me | solution 1 for GlobalTheory.IdeleArchBound.isCompact_inf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:46:52.240195+00:00
-- url     : https://prove2.me/submissions/2c7e01ec-a8f9-47c5-85af-869d53bbe04f

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DecayNonneg
import Definitions.hex_e5.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsInfEqOne
import Definitions.hex_cc.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleDecayMeasurable
import Definitions.hex_a4.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleStabilizerIsOpen
import Definitions.hex_d5.hex_22.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MinkowskiIdealBound_MinkReal
import Definitions.hex_ef.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleStabilizerDecayIntegralFinite
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.IdeleArchBound
open scoped ENNReal
open scoped Classical
open mixedEmbedding GlobalTheory.IdeleDecay GlobalTheory.IdeleTate
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {F E}
variable (F)
namespace GlobalTheory.IdeleArchBound
theorem _root_.solution (R : ℝ) : IsCompact {a : Ainf F | ‖InfiniteAdeleRing.ringEquiv_mixedSpace F a‖ ≤ R} := by
  let e := InfiniteAdeleRing.ringEquiv_mixedSpace F
  have hc : Continuous e.symm := by
    refine continuous_pi fun v => ?_
    rcases v.isReal_or_isComplex with hv | hv
    · rw [(InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal hv).isEmbedding.continuous_iff]
      exact ((continuous_apply _).comp continuous_fst).congr fun y =>
        (congrFun (congrArg Prod.fst (e.apply_symm_apply y)) ⟨v, hv⟩).symm
    · rw [(InfinitePlace.Completion.isometry_extensionEmbedding v).isEmbedding.continuous_iff]
      exact ((continuous_apply _).comp continuous_snd).congr fun y =>
        (congrFun (congrArg Prod.snd (e.apply_symm_apply y)) ⟨v, hv⟩).symm
  convert (isCompact_closedBall (0 : mixedSpace F) R).image hc using 1
  ext a
  constructor
  · intro ha
    exact ⟨e a, mem_closedBall_zero_iff.2 ha, e.symm_apply_apply a⟩
  · rintro ⟨y, hy, rfl⟩
    change ‖e (e.symm y)‖ ≤ R
    rw [e.apply_symm_apply]
    exact mem_closedBall_zero_iff.1 hy
end GlobalTheory.IdeleArchBound
