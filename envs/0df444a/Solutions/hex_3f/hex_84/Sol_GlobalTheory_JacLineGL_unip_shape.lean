-- Prove2me | solution 1 for GlobalTheory.JacLineGL.unip_shape
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:01:11.127524+00:00
-- url     : https://prove2.me/submissions/b294ec2e-41d6-4a86-be36-c20b69dd5820

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_8f.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsJacMapZero
import Definitions.hex_23.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedRepresentationIrreducible
import Definitions.hex_15.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryCharInducedJacquetStatement
import Definitions.hex_f0.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetMapIntertwinerUnique
import Theorems.hex_ae.hex_33.Thm_GlobalTheory_JacLineGL_jacquet_line_block_inl
import Theorems.hex_23.hex_4d.Thm_GlobalTheory_JacLineGL_jacquet_line_block_inr_inl
import Theorems.hex_ae.hex_ce.Thm_GlobalTheory_JacLineGL_jacquet_line_block_inr_inr
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_7e.hex_eb.Thm_GlobalTheory_OneFunctional_Iso_trans
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_5c.hex_c9.Thm_GlobalTheory_SmGL_mem_unipRad
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.KSplit GlobalTheory.RankFibre GlobalTheory.IndLineGL
open scoped TensorProduct
open GlobalTheory GlobalTheory.JacLineGL
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.JacLineGL
theorem _root_.solution {a b : ℕ} {u : GL (Fin (a + (b + 2))) k} (hu : u ∈ unipRad k (part3 a b)) :
    u.val.submatrix (JacLine.blk3 a b) (JacLine.blk3 a b) =
      fromBlocks 1 (of fun i j => u.val (JacLine.blk3 a b (Sum.inl i)) (JacLine.blk3 a b (Sum.inr j))) 0
        (fromBlocks 1 (of fun i j => u.val (JacLine.blk3 a b (Sum.inr (Sum.inl i)))
          (JacLine.blk3 a b (Sum.inr (Sum.inr j)))) 0 1) := by
  obtain ⟨h1, h2⟩ := mem_unipRad.1 hu
  have h3 := mem_parab_iff.1 h1
  ext (i | i | i) (j | j | j) <;> rw [submatrix_apply]
  · exact (congrArg₂ u.val (jacquet_line_block_inl a b i) (jacquet_line_block_inl a b j)).trans (h2 0 i j)
  · rfl
  · rfl
  · exact (congrArg₂ u.val (jacquet_line_block_inr_inl a b i) (jacquet_line_block_inl a b j)).trans (h3 1 0 i j (by decide))
  · exact (congrArg₂ u.val (jacquet_line_block_inr_inl a b i) (jacquet_line_block_inr_inl a b j)).trans (h2 1 i j)
  · rfl
  · exact (congrArg₂ u.val (jacquet_line_block_inr_inr a b i) (jacquet_line_block_inl a b j)).trans (h3 2 0 i j (by decide))
  · exact (congrArg₂ u.val (jacquet_line_block_inr_inr a b i) (jacquet_line_block_inr_inl a b j)).trans (h3 2 1 i j (by decide))
  · exact (congrArg₂ u.val (jacquet_line_block_inr_inr a b i) (jacquet_line_block_inr_inr a b j)).trans (h2 2 i j)
end GlobalTheory.JacLineGL
