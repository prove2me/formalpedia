-- Prove2me | Definitions.hex_ae.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMonHomExtensionOpenPartFieldStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMonHomExtensionOpenPartFieldStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T09:17:06.534253+00:00
-- url     : https://prove2.me/theorems/aee7d623-59ef-508b-8e5a-f2d137826d46
-- title:
--   Exists Mon Hom Extension Open Part Field Statement
-- statement:
--   Definitions and structural lemmas for Exists Mon Hom Extension Open Part Field Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMonHomExtensionOpenPartFieldStatement.lean

import Mathlib
import Definitions.hex_52.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMonHomExtensionOpenPartField
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppInjectiveOfIsDominant
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_96.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueFactorCompletedStalkOfMap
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


