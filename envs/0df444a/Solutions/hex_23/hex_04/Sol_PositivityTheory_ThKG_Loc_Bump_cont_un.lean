-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.Bump.cont_un
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T14:43:44.166318+00:00
-- url     : https://prove2.me/submissions/2b38f79d-b2e3-479d-93ae-cf0873e9404e

import Definitions.hex_dd.hex_68.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_ArchSlice
import Definitions.hex_6e.hex_72.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_DictHaar
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_29.hex_83.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_TracePiReal
import Theorems.hex_44.hex_16.Thm_PositivityTheory_ThKG_Loc_Bump_cont_lft
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_33.hex_4e.Thm_GlobalTheory_Doubling_isTopologicalRing_tens
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_3b.hex_50.Thm_GlobalTheory_OpTrace_IsTraceClass_add
import Theorems.hex_e7.hex_e9.Thm_GlobalTheory_Orb_HasOrbInt_add
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_ed.hex_4f.Thm_GlobalTheory_SplitHecke_IntM_add
import Theorems.hex_b4.hex_e7.Thm_GlobalTheory_SplitHecke_IntM_sub
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Bump
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open PositivityTheory.ThKG.Loc.Cone
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open GlobalTheory.Doubling
namespace PositivityTheory.ThKG.Loc.Bump
theorem _root_.solution (h : IsCMExt F E σ) (τ) : Continuous (un h τ) := by
  haveI := isTopologicalRing_tens (F := F) (E := E) (R := AF F)
  have hu : Continuous (uv h τ) := continuous_const.add ((cont_lft h τ).comp (continuous_id.sub continuous_const))
  have h2 : Continuous fun c : {c : InfinitePlace F → ℂ // ∀ w, c w ≠ 0} => uv h τ fun w => (c.1 w)⁻¹ :=
    hu.comp (continuous_pi fun w => ((continuous_apply w).comp continuous_subtype_val).inv₀ fun c => c.2 w)
  have h3 : Continuous fun c => (un h τ c).1 := Units.continuous_iff.2 ⟨hu.comp continuous_subtype_val, h2⟩
  exact h3.subtype_mk _
end PositivityTheory.ThKG.Loc.Bump
