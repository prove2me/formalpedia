-- Prove2me | Definitions.hex_e2.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsMapMulRightEqSmul
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsMapMulRightEqSmul
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T06:15:35.238669+00:00
-- url     : https://prove2.me/theorems/e23d309b-3c2b-4c60-b338-5e768d501ca2
-- title:
--   Exists Map Mul Right Eq Smul
-- statement:
--   Definitions and structural lemmas for Exists Map Mul Right Eq Smul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsMapMulRightEqSmul.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
namespace GlobalTheory.IwasawaShape
variable {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
end GlobalTheory.IwasawaShape


