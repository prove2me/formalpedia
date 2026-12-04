-- Prove2me | Definitions.hex_48.hex_57.Def_Development_WeilBound_CoreStatements_FlagImmersions_ExistsRightInv
-- name    : Development_WeilBound_CoreStatements_FlagImmersions_ExistsRightInv
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T00:21:59.362511+00:00
-- url     : https://prove2.me/theorems/4857db65-bd31-533e-a817-213126a61223
-- title:
--   Exists Right Inv
-- statement:
--   Definitions and structural lemmas for Exists Right Inv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/ExistsRightInv.lean

import Definitions.hex_f9.hex_6d.Def_Development_WeilBound_CoreStatements_FlagImmersions_Transport
import Definitions.hex_3c.hex_a3.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace RootFieldNumerics
open NumberField Filter Topology Matrix
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.PB
open scoped ComplexOrder
namespace PM
end PM
open PM
end RootFieldNumerics


