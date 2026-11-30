-- Prove2me | Definitions.hex_eb.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UnitFrameRealUnitaryOrbitGramRigid
-- name    : Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UnitFrameRealUnitaryOrbitGramRigid
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T09:35:36.881223+00:00
-- url     : https://prove2.me/theorems/eba0ebc6-5d12-5b81-b69d-c3034fb1f352
-- title:
--   Unit Frame Real Unitary Orbit Gram Rigid
-- statement:
--   Definitions and structural lemmas for Unit Frame Real Unitary Orbit Gram Rigid, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/UnitFrameRealUnitaryOrbitGramRigid.lean

import Mathlib
import Definitions.hex_aa.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsProbabilityMeasureAutQuotientNormalized
import Definitions.hex_6e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsometryApplyEqOfFormSubNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open MeasureTheory Topology Matrix NumberField ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHaarVolume
open scoped ENNReal
namespace GlobalTheory.PeterssonRigid
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
end GlobalTheory.PeterssonRigid


