-- Prove2me | solution 1 for GlobalTheory.Core.Rk.FamInh.recd_sameWord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:16:24.387988+00:00
-- url     : https://prove2.me/submissions/d71426cb-1921-4fae-9feb-36e5a4ea9ab5

import Mathlib
import Definitions.hex_4c.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealisedChainTorusEq
import Definitions.hex_32.hex_eb.Def_Formalism_SharpRestriction_FamCore
import Definitions.hex_1b.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership
import Definitions.hex_e7.hex_7d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowGat
import Definitions.hex_8d.hex_af.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowW
import Definitions.hex_bc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyRecordOfLocStage
import Definitions.hex_54.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DvdOfEqMulIntegral
import Definitions.hex_6e.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RankConditionRankOneIffEqZero
import Theorems.hex_93.hex_c1.Thm_GlobalTheory_Core_Rk_SameWord_sameTops


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ NumberField Module
open GlobalTheory.Core.Rk.FamInh
variable (p : LvP)
namespace GlobalTheory.Core.Rk.FamInh
theorem _root_.solution (t c N s u p' t' c' N' s' u') :
    SameWord (recd p t c N s) u (recd p' t' c' N' s') u' ↔ t = t' ∧ c = c' := by
  constructor
  · intro h
    exact ⟨Formalism.HC.Frame.A.val_injective _ h.unitVector_val_eq, (recd_sameTops ..).1 h.sameTops⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨recd_sameHost .., rfl, fun _ _ _ => HEq.rfl⟩
end GlobalTheory.Core.Rk.FamInh
