-- Prove2me | Definitions.hex_ad.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLevelGroupAction
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLevelGroupAction
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T23:25:51.322107+00:00
-- url     : https://prove2.me/theorems/ad949f46-337a-5ac9-8c0f-66ef12fb48f0
-- title:
--   Etale Level Group Action
-- statement:
--   Definitions and structural lemmas for Etale Level Group Action, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleLevelGroupAction.lean

import Mathlib
import Definitions.hex_1b.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LebesgueSelfdualForDotCharacter
import Definitions.hex_f2.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsEtLevOver
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.EtLev


