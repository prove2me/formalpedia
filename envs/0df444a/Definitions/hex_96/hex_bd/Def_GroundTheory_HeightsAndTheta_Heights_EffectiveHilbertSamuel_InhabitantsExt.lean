-- Prove2me | Definitions.hex_96.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_InhabitantsExt
-- name    : GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_InhabitantsExt
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T11:40:55.403183+00:00
-- url     : https://prove2.me/theorems/96bdf91f-3f16-5eb7-b824-91c016baddac
-- title:
--   Inhabitants Ext
-- statement:
--   Definitions and structural lemmas for Inhabitants Ext, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/InhabitantsExt.lean

import Mathlib
import Definitions.hex_af.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_Inhabitants
import Definitions.hex_c7.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtDelta
import Definitions.hex_bd.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtCompact
import Definitions.hex_bb.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtNonInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.EffectiveHS
open MeasureTheory Set ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GroundTheory.Heights₂.Heights.HilbertSamuel
open scoped ENNReal
noncomputable section
namespace ExtInhabitants
def c0 : Fin (flatAtlas 1).n := ⟨0, Nat.one_pos⟩
def exZdz : Fin (flatAtlas 1).n → (Fin 1 → ℂ) → ℂ := fun _ y => y 0
end ExtInhabitants
open ExtInhabitants
end
end GroundTheory.Heights₂.Heights.EffectiveHS


