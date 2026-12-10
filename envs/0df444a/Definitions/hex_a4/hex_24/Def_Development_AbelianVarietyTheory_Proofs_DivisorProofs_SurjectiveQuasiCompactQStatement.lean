-- Prove2me | Definitions.hex_a4.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurjectiveQuasiCompactQStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurjectiveQuasiCompactQStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-10T06:10:34.95009+00:00
-- url     : https://prove2.me/theorems/a424323a-2643-5717-ac4c-b5d64d3462e4
-- title:
--   Surjective Quasi Compact QStatement
-- statement:
--   Definitions and structural lemmas for Surjective Quasi Compact QStatement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SurjectiveQuasiCompactQStatement.lean

import Mathlib
import Definitions.hex_49.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurjectiveQuasiCompactQ
import Mathlib
import Definitions.hex_ea.hex_24.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsLinearHomPull
import Definitions.hex_e6.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothRayQuotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.RayEv
attribute [local instance] Over.cartesianMonoidalCategory


