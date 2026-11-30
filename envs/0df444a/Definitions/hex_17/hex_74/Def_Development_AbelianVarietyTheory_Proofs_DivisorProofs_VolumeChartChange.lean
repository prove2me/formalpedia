-- Prove2me | Definitions.hex_17.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolumeChartChange
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolumeChartChange
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T20:47:23.138266+00:00
-- url     : https://prove2.me/theorems/17742b9f-b056-5c14-8076-cc25cd97bd46
-- title:
--   Volume Chart Change
-- statement:
--   Definitions and structural lemmas for Volume Chart Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VolumeChartChange.lean

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open KaehlerDifferential GlobalTheory.CechDR
namespace GlobalTheory.PD
section Alt
variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
end Alt
end GlobalTheory.PD


