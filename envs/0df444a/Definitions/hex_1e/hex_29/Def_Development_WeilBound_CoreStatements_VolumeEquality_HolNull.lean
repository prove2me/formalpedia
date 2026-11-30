-- Prove2me | Definitions.hex_1e.hex_29.Def_Development_WeilBound_CoreStatements_VolumeEquality_HolNull
-- name    : Development_WeilBound_CoreStatements_VolumeEquality_HolNull
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T14:50:10.41232+00:00
-- url     : https://prove2.me/theorems/1e296496-c0b1-599d-b211-0db7f2cb2d0f
-- title:
--   Hol Null
-- statement:
--   Definitions and structural lemmas for Hol Null, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/HolNull.lean

import Definitions.hex_56.hex_be.Def_Development_WeilBound_CoreStatements_VolumeEquality_RootBranches
import Definitions.hex_85.hex_d7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ValAtLem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace SheetDecomposition
open AlgebraicGeometry CategoryTheory MeasureTheory Filter Topology
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.TB.ValAt
end SheetDecomposition


