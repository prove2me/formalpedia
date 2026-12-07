-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.TransformEmbeddingBlocks.colT_emb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:31:12.793855+00:00
-- url     : https://prove2.me/submissions/3567f68b-1d4b-478a-90a1-305265c9c7e3

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_e6.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuotientAverageMapLatticeEquiv
import Definitions.hex_45.hex_25.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_TransformEmbeddingBlocks
import Theorems.hex_df.hex_83.Thm_PositivityTheory_AdelicQuotientData_TransformEmbeddingBlocks_eqv_apply
import Theorems.hex_b7.hex_77.Thm_PositivityTheory_AdelicQuotientData_TransformEmbeddingBlocks_mem_eqv
import Theorems.hex_99.hex_d4.Thm_PositivityTheory_AdelicQuotientData_TransformEmbeddingBlocks_emb_blkU
import Theorems.hex_3f.hex_d3.Thm_PositivityTheory_AdelicQuotientData_TransformEmbeddingBlocks_dot_eqv
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_91.hex_a1.Thm_GlobalTheory_CuspGeneric_avg_equiv
import Theorems.hex_db.hex_ef.Thm_GlobalTheory_CuspGeneric_isCoLat_ratV
import Theorems.hex_3c.hex_9e.Thm_GlobalTheory_CuspGeneric_per_coef
import Theorems.hex_18.hex_4f.Thm_GlobalTheory_CuspRep_Generic_hl_of_good
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.jumpWindows PositivityTheory.RgJS
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.Spherical
open scoped ENNReal ComplexConjugate
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.AdelicQuotientData
open PositivityTheory.AdelicQuotientData.TransformEmbeddingBlocks
variable {E : Type} [Field E] [NumberField E]
namespace PositivityTheory.AdelicQuotientData.TransformEmbeddingBlocks
theorem _root_.solution {ψ : AddChar (Ad E) ℂ} (hψ : StdPsi ψ) {k m j : ℕ} (hkm : k ≤ m) (hj : j < k)
    (ι : GA E k →* GA E m) (hι : IsEmb ι) (G : GA E m → ℂ) (hG : Good ψ j G) :
    colT ψ j (fun g => G (ι g)) = fun g => colT ψ j G (ι g) := by
  funext g
  unfold colT coefF
  refine Eq.trans ?_ (avg_equiv _ _ _ _ (isCoLat_ratV E _) (isCoLat_ratV E _) (eqv hkm hj) (mem_eqv hkm hj) _
    (per_coef hψ (eLast m j) hG.cont (GlobalTheory.CuspRep.Generic.hl_of_good hG le_rfl) (ι g)))
  congr 1
  funext x
  rw [eqv_apply, dot_eqv]
  beta_reduce
  rw [map_mul, emb_blkU hkm hj ι hι]
end PositivityTheory.AdelicQuotientData.TransformEmbeddingBlocks
