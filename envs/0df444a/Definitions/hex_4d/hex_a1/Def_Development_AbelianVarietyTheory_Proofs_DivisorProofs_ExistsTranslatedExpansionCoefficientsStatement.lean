-- Prove2me | Definitions.hex_4d.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTranslatedExpansionCoefficientsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTranslatedExpansionCoefficientsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:07:50.084364+00:00
-- url     : https://prove2.me/theorems/4da1002b-88f8-5daa-9402-6ee3b8fe0cfd
-- title:
--   Exists Translated Expansion Coefficients Statement
-- statement:
--   Definitions and structural lemmas for Exists Translated Expansion Coefficients Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTranslatedExpansionCoefficientsStatement.lean

import Mathlib
import Definitions.hex_d0.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTranslatedExpansionCoefficients
import Definitions.hex_e7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapsAtExpLeB
import Definitions.hex_6f.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnifPreCharacterGroupIso
import Definitions.hex_c0.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationTrivialisationsCorrespond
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


