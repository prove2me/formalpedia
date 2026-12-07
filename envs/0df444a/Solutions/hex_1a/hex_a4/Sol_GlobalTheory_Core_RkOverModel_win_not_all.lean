-- Prove2me | solution 1 for GlobalTheory.Core.RkOverModel.win_not_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:41:13.500839+00:00
-- url     : https://prove2.me/submissions/b683546a-bad1-4e7d-b5c3-3488f78a928a

import Mathlib
import Definitions.hex_4c.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealisedChainTorusEq
import Definitions.hex_6e.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RankConditionRankOneIffEqZero
import Definitions.hex_32.hex_eb.Def_Formalism_SharpRestriction_FamCore
import Definitions.hex_1b.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership
import Definitions.hex_e7.hex_7d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowGat
import Definitions.hex_8d.hex_af.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowW
import Definitions.hex_bc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyRecordOfLocStage
import Definitions.hex_17.hex_62.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HypOver
import Theorems.hex_3b.hex_51.Thm_GlobalTheory_Core_RkFamModel_rankCondition_rankOne_iff_eq_zero
import Theorems.hex_3c.hex_5a.Thm_GlobalTheory_Core_RkFamModel_recd_sameTops
import Theorems.hex_44.hex_9e.Thm_Formalism_HC_Frame_val_ofNat_of_lt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.RkOverModel
open Formalism.BasicNotions GlobalTheory.Core.Rk GlobalTheory.Core.Rk.FamInh
namespace GlobalTheory.Core.RkOverModel
theorem _root_.solution (p : LvP) : (famSome p).RKWin ∧ ¬ (famSome p).RKAll := by
  constructor
  · exact ⟨0, fun x _ _ u₀ hu => ⟨((Formalism.BasicNotions.Examples₂.R0.ofNat u₀), (0 : Fin 2)), Formalism.BasicNotions.Examples₂.R0.val_ofNat_of_lt hu, (recd_sameTops ..).2 rfl, (),
      (rankCondition_rankOne_iff_eq_zero ..).2 rfl⟩⟩
  · rintro ⟨x₀, h⟩
    obtain ⟨u, hu⟩ := h x₀ le_rfl ((0 : Formalism.BasicNotions.Examples₂.R0.A), (1 : Fin 2))
    exact absurd ((rankCondition_rankOne_iff_eq_zero p 0 0 (1 : Fin 2) u).1 hu) (by decide)
end GlobalTheory.Core.RkOverModel
