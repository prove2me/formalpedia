-- Prove2me | solution 1 for PositivityTheory.ThK.PT.isQuad_Ev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T22:52:46.485104+00:00
-- url     : https://prove2.me/submissions/723eed06-5d2c-46a4-b8fa-8be79b61ab60

import Definitions.hex_8e.hex_bc.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_HypothesesAtTripleAlg
import Definitions.hex_1d.hex_41.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_VaceigenDual
import Definitions.hex_cd.hex_fb.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_IwasAd
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_21.hex_24.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_HypothesesAtTripleLoc
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_0b.hex_12.Thm_Formalism_L2_Pj_FJ_exists_basis
import Theorems.hex_d4.hex_ce.Thm_Formalism_L2_Pj_conj_conj
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c4.hex_9d.Thm_Formalism_MainNotions_UnusedSlot33_HK_conj_conj
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_55.hex_01.Thm_GlobalTheory_FockBasisMatrix_exists_basis
import Theorems.hex_90.hex_8b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnitaryHeckeCharacterIdele_conj_conj
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_68.hex_3d.Thm_GlobalTheory_LFun_InertChart_conj_conj
import Theorems.hex_11.hex_a3.Thm_GlobalTheory_LFun_InertChart_conj_ne
import Theorems.hex_92.hex_4d.Thm_GlobalTheory_LFun_IsParamVec_ne_zero
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_13.hex_f1.Thm_GlobalTheory_Mem_EtaExt_conj_conj
import Theorems.hex_e3.hex_f5.Thm_GlobalTheory_Mem_InfGroup_conj_conj
import Theorems.hex_ab.hex_b5.Thm_GlobalTheory_QNorm_IsQuad_conj_conj
import Theorems.hex_e4.hex_07.Thm_GlobalTheory_QuadNormBase_exists_basis
import Theorems.hex_58.hex_cc.Thm_GlobalTheory_SectionLimit_exists_basis
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_a8.hex_fc.Thm_GlobalTheory_VVRank_exists_basis
import Theorems.hex_f3.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_TraceIntegralBasis_conj_conj
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThK PositivityTheory.ThK.PT
open scoped Matrix TensorProduct
open NumberField IsDedekindDomain Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.LFun.InertChart GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.UG (IsInertAt)
open Neutral.B1 (localIdele)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ}
  {v : Pl F} {w : HeightOneSpectrum (𝓞 E)}
namespace PositivityTheory.ThK.PT
theorem _root_.solution (hσ : IsCMExt F E σ) (v : Pl F) : ∃ ξ, IsQuad (cV σ v) ξ := by
  obtain ⟨δ, b, hδ, h0, h1, -⟩ := GlobalTheory.QuadNormBase.exists_basis F E σ hσ.2.2.1 (conj_conj hσ) (not_forall.1 (conj_ne hσ))
  refine ⟨inclR (F := F) (Fv F v) (b 1), (b.ne_zero 1).isUnit.map _, ?_, Algebra.TensorProduct.basis (Fv F v) b, ?_, ?_⟩
  · change inclR (F := F) (Fv F v) (σ (b 1)) = _
    rw [h1, map_neg]
  · rw [Algebra.TensorProduct.basis_apply, h0]; rfl
  · rw [Algebra.TensorProduct.basis_apply]; rfl
end PositivityTheory.ThK.PT
