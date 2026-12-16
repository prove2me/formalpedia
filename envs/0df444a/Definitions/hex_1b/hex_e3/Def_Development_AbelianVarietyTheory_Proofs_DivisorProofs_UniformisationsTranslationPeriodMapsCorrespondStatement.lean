-- Prove2me | Definitions.hex_1b.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationsTranslationPeriodMapsCorrespondStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationsTranslationPeriodMapsCorrespondStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:08:54.882015+00:00
-- url     : https://prove2.me/theorems/1be3518f-55d5-5477-aa55-3800b6587791
-- title:
--   Uniformisations Translation Period Maps Correspond Statement
-- statement:
--   Definitions and structural lemmas for Uniformisations Translation Period Maps Correspond Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformisationsTranslationPeriodMapsCorrespondStatement.lean

import Mathlib
import Definitions.hex_7e.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationsTranslationPeriodMapsCorrespond
import Definitions.hex_e7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapsAtExpLeB
import Definitions.hex_6f.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnifPreCharacterGroupIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum


