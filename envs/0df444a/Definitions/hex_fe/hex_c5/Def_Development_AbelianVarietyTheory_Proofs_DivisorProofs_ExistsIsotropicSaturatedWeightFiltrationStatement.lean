-- Prove2me | Definitions.hex_fe.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsotropicSaturatedWeightFiltrationStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsotropicSaturatedWeightFiltrationStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T02:47:22.963374+00:00
-- url     : https://prove2.me/theorems/fec54da5-de38-56a8-b6c5-bf3ca61001c8
-- title:
--   Exists Isotropic Saturated Weight Filtration Statement
-- statement:
--   Definitions and structural lemmas for Exists Isotropic Saturated Weight Filtration Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsotropicSaturatedWeightFiltrationStatement.lean

import Mathlib
import Definitions.hex_0c.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsotropicSaturatedWeightFiltration
import Mathlib
import Definitions.hex_dd.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltGraded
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


