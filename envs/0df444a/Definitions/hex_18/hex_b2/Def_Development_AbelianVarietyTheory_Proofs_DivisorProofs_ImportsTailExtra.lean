-- Prove2me | Definitions.hex_18.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsTailExtra
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsTailExtra
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T02:54:08.080666+00:00
-- url     : https://prove2.me/theorems/18b22124-528c-5b9f-9f81-629fbd954764
-- title:
--   Imports Tail Extra
-- statement:
--   Definitions and structural lemmas for Imports Tail Extra, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ImportsTailExtra.lean

import Mathlib
import Definitions.hex_dd.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltGraded
import Definitions.hex_ea.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLowerDatumOfIsotropicSaturatedStatement
import Definitions.hex_fe.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsotropicSaturatedWeightFiltrationStatement
import Definitions.hex_6d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLowerObjectAbelianPartTateIsometryStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


