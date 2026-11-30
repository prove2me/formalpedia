-- Prove2me | Definitions.hex_3c.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_Imports
-- name    : GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_Imports
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T04:10:42.180611+00:00
-- url     : https://prove2.me/theorems/3c297241-3611-47a3-acee-5d7e3757fd71
-- title:
--   Imports
-- statement:
--   Definitions and structural lemmas for Imports, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/Imports.lean

import Mathlib
import Definitions.hex_04.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSerreConditions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.ComplexSets
def SerreNormalOfRegularDepth.Statement : Prop :=
  ∀ (A : Type) [CommRing A], IsNoetherianRing A → SerreR A 1 → SerreS A 2 → NormalRing A
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.ComplexSets


