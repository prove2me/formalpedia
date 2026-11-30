-- Prove2me | Definitions.hex_b8.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SegmentLinkedShift
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SegmentLinkedShift
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T06:16:09.688962+00:00
-- url     : https://prove2.me/theorems/b8b515ab-fe54-587b-abe4-a6efb404499e
-- title:
--   Segment Linked Shift
-- statement:
--   Definitions and structural lemmas for Segment Linked Shift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SegmentLinkedShift.lean

import Mathlib
import Definitions.hex_08.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitarisableSegmentTwistPrecedesAddOneLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL
noncomputable section
namespace GlobalTheory.SmGL.Segment
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end GlobalTheory.SmGL.Segment


