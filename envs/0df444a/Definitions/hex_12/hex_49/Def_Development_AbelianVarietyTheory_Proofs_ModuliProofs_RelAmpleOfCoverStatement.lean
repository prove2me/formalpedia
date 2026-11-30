-- Prove2me | Definitions.hex_12.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RelAmpleOfCoverStatement
-- name    : Development_AbelianVarietyTheory_Proofs_ModuliProofs_RelAmpleOfCoverStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T09:04:14.829995+00:00
-- url     : https://prove2.me/theorems/1249cc4e-b75e-58ea-b09f-283d78aaa148
-- title:
--   Rel Ample Of Cover Statement
-- statement:
--   Definitions and structural lemmas for Rel Ample Of Cover Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/RelAmpleOfCoverStatement.lean

import Mathlib
import Definitions.hex_a3.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RelAmpleOfCover
import Definitions.hex_42.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueHom
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM


