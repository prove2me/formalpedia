-- Prove2me | Definitions.hex_59.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteNormalizationIntegralSectionsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteNormalizationIntegralSectionsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:05:20.099747+00:00
-- url     : https://prove2.me/theorems/59180d04-89a9-5d8c-b420-66d0ba8f5847
-- title:
--   Exists Finite Normalization Integral Sections Statement
-- statement:
--   Definitions and structural lemmas for Exists Finite Normalization Integral Sections Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteNormalizationIntegralSectionsStatement.lean

import Mathlib
import Definitions.hex_f5.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteNormalizationIntegralSections
import Definitions.hex_3f.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinSubRange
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


