-- Prove2me | Definitions.hex_07.hex_40.Def_Development_WeilBound_ThetaLifts_SphericalLattices_MemRangeOfEntries
-- name    : Development_WeilBound_ThetaLifts_SphericalLattices_MemRangeOfEntries
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T13:57:26.606477+00:00
-- url     : https://prove2.me/theorems/07403c2c-f2d2-5911-b3c0-0a3fb807ac1e
-- title:
--   Mem Range Of Entries
-- statement:
--   Definitions and structural lemmas for Mem Range Of Entries, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/MemRangeOfEntries.lean

import Definitions.hex_ce.hex_b4.Def_Development_WeilBound_ThetaLifts_SphericalLattices_LocCommSt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.Sph.M2
open Matrix Formalism.UG GlobalTheory.CompanionTheory.VacLoc.BigCellLocal
namespace Comm
section Abs
variable {L : Type} [Field L] (O : Subring L) {n : Type} [Fintype n] [DecidableEq n]
end Abs
section Grp
variable {G : Type} [Group G]
end Grp
section Val
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
end Val
end Comm
end PositivityTheory.Sph.M2
end


