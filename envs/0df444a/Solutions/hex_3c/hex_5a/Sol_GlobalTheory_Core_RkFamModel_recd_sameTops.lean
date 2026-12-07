-- Prove2me | solution 1 for GlobalTheory.Core.RkFamModel.recd_sameTops
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:43:23.805707+00:00
-- url     : https://prove2.me/submissions/176a84fc-6c96-4bda-9a34-63ffab4b33a5

import Mathlib
import Definitions.hex_4c.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealisedChainTorusEq
import Definitions.hex_6e.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RankConditionRankOneIffEqZero
import Definitions.hex_32.hex_eb.Def_Formalism_SharpRestriction_FamCore
import Definitions.hex_1b.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership
import Definitions.hex_e7.hex_7d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowGat
import Definitions.hex_8d.hex_af.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowW
import Definitions.hex_bc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyRecordOfLocStage
import Definitions.hex_17.hex_62.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HypOver
import Theorems.hex_39.hex_42.Thm_Formalism_FrobeniusOrbits_mem_Psi_iff
import Theorems.hex_c0.hex_ae.Thm_Formalism_HC_Frame_mem_Psi_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.RkFamModel
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ GlobalTheory.Core.Rk NumberField Module
namespace GlobalTheory.Core.RkFamModel
theorem _root_.solution (t c N s t' c' N' s') : SameTops (recd t c N s) (recd t' c' N' s') ↔ c = c' := by
  constructor
  · intro H
    have := (H ⟨R0.tau1 0, (Formalism.HC.Frame.mem_Psi_iff _).2 rfl⟩ ⟨R0.tau1 0, (Formalism.HC.Frame.mem_Psi_iff _).2 rfl⟩
      ⟨(0 : R0.A), Finset.mem_univ _⟩ ⟨(0 : R0.A), Finset.mem_univ _⟩
      (show 0 < R0.k by decide) (show 0 < R0.k by decide) rfl rfl rfl).1
    have h2 : hc0.u ⟨0, by decide⟩ + (c : ℚ) = hc0.u ⟨0, by decide⟩ + (c' : ℚ) := this
    exact_mod_cast add_left_cancel h2
  · rintro rfl τ τ' _ _ h h' _ _ _
    exact ⟨rfl, rfl⟩
end GlobalTheory.Core.RkFamModel
