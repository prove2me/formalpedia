-- Prove2me | solution 1 for Formalism.L2.SG.NGCut.CorankRelation.Xsp_Hp_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T20:52:50.098476+00:00
-- url     : https://prove2.me/submissions/152dbe18-59cc-4ad0-b2c8-4d250d17dd41

import Mathlib
import Definitions.hex_e1.hex_93.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StepHeightOfNormOne
import Definitions.hex_ae.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGram
import Definitions.hex_25.hex_3e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_DensInertDisplayHolds
import Definitions.hex_ce.hex_c5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PairCorankPositivity_FinrankOrthAddLe
import Definitions.hex_a8.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CorankRelation
import Theorems.hex_2c.hex_9b.Thm_Formalism_L2_SG_NGCut_CorankRelation_span_pair_orth_eq_zero
import Theorems.hex_93.hex_73.Thm_Formalism_L2_SG_NGCut_CorankRelation_Xsp_le_span
import Theorems.hex_92.hex_07.Thm_Formalism_L2_SG_NGCut_CorankRelation_hT_eq_zero_of_mem_Hp
import Theorems.hex_1c.hex_9f.Thm_PI_PairCorankPos_W_frame_mem_UUE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open scoped Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGCut Formalism.L2.SG.NGCut.CorankRelation
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
namespace Formalism.L2.SG.NGCut.CorankRelation
theorem _root_.solution {T T' : E} (Λ : Submodule (𝓞 E) S.V) (hΛ : Submodule.IsLattice E Λ)
    (F : LFlag S r T) (F' : LFlag S r T') (hL : IsLift Λ F) (hL' : IsLift Λ F') (hG : Gval F F' ≠ 0)
    {x : S.V} (hx : x ∈ Xsp F) (hH : x ∈ Hp Λ F F') : x = 0 := by
  refine span_pair_orth_eq_zero F.fl F'.fl hG x (Xsp_le_span F.fl F'.fl hx) fun i => ?_
  exact hT_eq_zero_of_mem_Hp Λ F F' hH (PI.PairCorankPos.W.frame_mem_UUE Λ hΛ F F' hL hL' i)
end Formalism.L2.SG.NGCut.CorankRelation
