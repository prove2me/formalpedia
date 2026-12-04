-- Prove2me | Definitions.hex_4f.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PerCoordExistsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PerCoordExistsStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T01:38:12.997817+00:00
-- url     : https://prove2.me/theorems/4f563c35-5edd-5369-bdf0-663ec19ed692
-- title:
--   Per Coord Exists Statement
-- statement:
--   Definitions and structural lemmas for Per Coord Exists Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PerCoordExistsStatement.lean

import Mathlib
import Definitions.hex_62.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PerCoordExists
import Definitions.hex_4e.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHolPeriods
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PELU
open scoped Matrix


