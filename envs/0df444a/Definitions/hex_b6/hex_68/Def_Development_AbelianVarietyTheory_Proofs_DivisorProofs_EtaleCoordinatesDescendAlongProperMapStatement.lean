-- Prove2me | Definitions.hex_b6.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCoordinatesDescendAlongProperMapStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCoordinatesDescendAlongProperMapStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T02:50:29.80416+00:00
-- url     : https://prove2.me/theorems/b668ad10-0d2b-59a1-9085-6b8a6ed6bb91
-- title:
--   Etale Coordinates Descend Along Proper Map Statement
-- statement:
--   Definitions and structural lemmas for Etale Coordinates Descend Along Proper Map Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleCoordinatesDescendAlongProperMapStatement.lean

import Mathlib
import Definitions.hex_c5.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCoordinatesDescendAlongProperMap
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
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


