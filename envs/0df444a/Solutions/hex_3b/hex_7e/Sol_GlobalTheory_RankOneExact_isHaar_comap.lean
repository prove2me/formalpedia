-- Prove2me | solution 1 for GlobalTheory.RankOneExact.isHaar_comap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:36:51.599431+00:00
-- url     : https://prove2.me/submissions/1ac966b4-7548-41b5-80b9-82cf5e234e2d

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_cf.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RankOneEmbeddings
import Definitions.hex_e2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsHaarOnIffGroupsUnitaryUnipotent
import Definitions.hex_f1.hex_29.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MatGroupHaarUniqueFiniteCompactOpenPos
import Definitions.hex_d9.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsFrameConjUnitaryBlockEqUnitaryComplement
import Definitions.hex_49.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarVolumeThinTubeUnitaryProductAsymptoticStatement
import Definitions.hex_5b.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasDensityAtIdentityUnitaryGroupProbabilityStatement
import Definitions.hex_a0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RankOneUnitaryIntegrationFormulaExactConstant
import Theorems.hex_8b.hex_e9.Thm_GlobalTheory_RankOneExact_embA_memb
import Theorems.hex_44.hex_eb.Thm_GlobalTheory_RankOneExact_map_comap_embA
import Theorems.hex_b0.hex_29.Thm_Formalism_FourierDecayAlt_P_B2x3_emb_mul
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_46.hex_d7.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_Wb_emb_mul
import Theorems.hex_30.hex_c2.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_emb_mul
import Theorems.hex_75.hex_b8.Thm_GlobalTheory_MatHaar_lmulQ_cont
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.RankOneExact
open Formalism.FourierDecayAlt.B2 (embWb UWb zWeight)
open Formalism.FourierDecayAlt.P.RankOneEmbeddings.Wb
variable {k r : ℕ}
namespace GlobalTheory.RankOneExact
theorem _root_.solution {μ : Measure (Mt k r)} (h : IsHaarOn (UWb k r) μ) :
    PI.IsHaarOnM (UH (Hb k)) (μ.comap (embA k r)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : SigmaFinite ((μ.comap (embA k r)).map (embA k r)) := by rw [map_comap_embA h3]; exact h1
    exact SigmaFinite.of_map _ embA_memb.measurable.aemeasurable this
  · intro h0
    apply h2
    rw [← map_comap_embA h3, h0, Measure.map_zero]
  · rw [embA_memb.comap_apply]
    refine measure_mono_null ?_ h3
    rintro _ ⟨x, hx, rfl⟩ hx'
    rw [uwb_eq] at hx'
    obtain ⟨m, hm, e⟩ := hx'
    apply hx
    have : m = Matrix.of x := emb_inj e
    exact this ▸ hm
  · intro s hs
    apply embA_memb.map_injective
    have hs' : embWb k r s ∈ UWb k r := by rw [uwb_eq]; exact ⟨s, hs, rfl⟩
    have hm : Measurable (PI.lmulQ s) := (GlobalTheory.MatHaar.lmulQ_cont s).measurable
    have hm' : Measurable (lmulM (embWb k r s) : Mt k r → Mt k r) :=
      (GlobalTheory.MatHaar.lmulQ_cont (embWb k r s)).measurable
    have e : embA k r ∘ PI.lmulQ s = lmulM (embWb k r s) ∘ embA k r := by
      funext x
      exact emb_mul s (Matrix.of x)
    show ((μ.comap (embA k r)).map (PI.lmulQ s)).map (embA k r) = (μ.comap (embA k r)).map (embA k r)
    rw [Measure.map_map embA_memb.measurable hm, e, ← Measure.map_map hm' embA_memb.measurable, map_comap_embA h3,
      h4 _ hs']
end GlobalTheory.RankOneExact
