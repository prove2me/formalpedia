-- Prove2me | Definitions.hex_89.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTateModuleIso
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTateModuleIso
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T03:45:35.845485+00:00
-- url     : https://prove2.me/theorems/89a22571-a53f-5d37-a9fe-e1ae292b2ea2
-- title:
--   Exists Tate Module Iso
-- statement:
--   Definitions and structural lemmas for Exists Tate Module Iso, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTateModuleIso.lean

import Mathlib
import Definitions.hex_25.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericCoordsDescendSubfield
import Definitions.hex_87.hex_27.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGPull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen


