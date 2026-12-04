-- Prove2me | Definitions.hex_69.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFieldUnitMemOpenArchimedeanUnits
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFieldUnitMemOpenArchimedeanUnits
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T22:31:50.395581+00:00
-- url     : https://prove2.me/theorems/69adf059-058f-5bcb-87c0-c403316ace06
-- title:
--   Exists Field Unit Mem Open Archimedean Units
-- statement:
--   Definitions and structural lemmas for Exists Field Unit Mem Open Archimedean Units, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFieldUnitMemOpenArchimedeanUnits.lean

import Mathlib
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep Matrix
namespace GlobalTheory.UnitsDense
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
end GlobalTheory.UnitsDense


