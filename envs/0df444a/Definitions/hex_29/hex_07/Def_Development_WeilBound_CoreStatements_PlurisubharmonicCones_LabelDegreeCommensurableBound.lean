-- Prove2me | Definitions.hex_29.hex_07.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_LabelDegreeCommensurableBound
-- name    : Development_WeilBound_CoreStatements_PlurisubharmonicCones_LabelDegreeCommensurableBound
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T08:55:15.78713+00:00
-- url     : https://prove2.me/theorems/2907e1a5-74b2-52e7-b090-8cc77b4be861
-- title:
--   Label Degree Commensurable Bound
-- statement:
--   Definitions and structural lemmas for Label Degree Commensurable Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/LabelDegreeCommensurableBound.lean

import Definitions.hex_d2.hex_c5.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsSmulMemEig
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights


