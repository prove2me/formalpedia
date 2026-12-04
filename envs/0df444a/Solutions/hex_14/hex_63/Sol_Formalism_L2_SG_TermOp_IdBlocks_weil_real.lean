-- Prove2me | solution 1 for Formalism.L2.SG.TermOp.IdBlocks.weil_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:39:36.333733+00:00
-- url     : https://prove2.me/submissions/83568eea-4bc4-40f3-b159-d9eb637a2dfc

import Definitions.hex_6e.hex_a9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_KExpCut
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Definitions.hex_f4.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHNeat
import Definitions.hex_f1.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IdBlocks
import Theorems.hex_e5.hex_c3.Thm_Formalism_L2_SG_TermOp_IdBlocks_weil_nonneg
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_d2.hex_d7.Thm_Formalism_MainNotions_BridgeCSB_Fil_neg
import Theorems.hex_bd.hex_54.Thm_Formalism_MainNotions_BridgeCSB_Fil_sub
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_bd.hex_a5.Thm_Formalism_MainNotions_S_LargeEv_mono
import Theorems.hex_30.hex_e5.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sub
import Theorems.hex_39.hex_1c.Thm_Formalism_MainNotions_S_OwnEv_mono
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate ENNReal InnerProductSpace
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.TermOp Formalism.L2.SG.TermOp.IdBlocks
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
namespace Formalism.L2.SG.TermOp.IdBlocks
theorem _root_.solution (μG μS ν : Measure G) [SFinite μS]
    (hweil : ∀ f : G → ℝ≥0∞, Measurable f → ∫⁻ x, f x ∂μG = ∫⁻ x, (∫⁻ s, f (s * x) ∂μS) ∂ν)
    (f : G → ℝ) (hf : Measurable f) (hfi : Integrable f μG) :
    (∀ᵐ x ∂ν, Integrable (fun s => f (s * x)) μS) ∧ Integrable (fun x => ∫ s, f (s * x) ∂μS) ν ∧
      ∫ x, f x ∂μG = ∫ x, ∫ s, f (s * x) ∂μS ∂ν := by
  obtain ⟨hp1, hp2, hp3⟩ := weil_nonneg μG μS ν hweil (fun x => max (f x) 0) (hf.max measurable_const)
    (fun x => le_max_right _ _) hfi.pos_part
  obtain ⟨hn1, hn2, hn3⟩ := weil_nonneg μG μS ν hweil (fun x => max (-f x) 0) (hf.neg.max measurable_const)
    (fun x => le_max_right _ _) hfi.neg_part
  have hsplit : ∀ y, f y = max (f y) 0 - max (-f y) 0 := fun y => (max_zero_sub_max_neg_zero_eq_self _).symm
  have hin : ∀ᵐ x ∂ν, ∫ s, f (s * x) ∂μS = ∫ s, max (f (s * x)) 0 ∂μS - ∫ s, max (-f (s * x)) 0 ∂μS := by
    filter_upwards [hp1, hn1] with x h1 h2
    rw [← integral_sub h1 h2]
    exact integral_congr_ae (Filter.Eventually.of_forall fun s => hsplit _)
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hp1, hn1] with x h1 h2
    exact (h1.sub h2).congr (Filter.Eventually.of_forall fun s => (hsplit _).symm)
  · exact (hp2.sub hn2).congr (hin.mono fun x hx => hx.symm)
  · rw [integral_congr_ae hin, integral_sub hp2 hn2, ← hp3, ← hn3, ← integral_sub hfi.pos_part hfi.neg_part]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => hsplit y)
end Formalism.L2.SG.TermOp.IdBlocks
