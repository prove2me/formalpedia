-- Prove2me | Definitions.hex_7f.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGeneratorTransportLinCombIsoStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGeneratorTransportLinCombIsoStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T09:55:50.653748+00:00
-- url     : https://prove2.me/theorems/7f458687-2241-56f0-901c-14d786b57317
-- title:
--   Exists Generator Transport Lin Comb Iso Statement
-- statement:
--   Definitions and structural lemmas for Exists Generator Transport Lin Comb Iso Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGeneratorTransportLinCombIsoStatement.lean

import Mathlib
import Definitions.hex_b9.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGeneratorTransportLinCombIso
import Mathlib
import Definitions.hex_e7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapsAtExpLeB
import Definitions.hex_6f.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnifPreCharacterGroupIso
import Definitions.hex_13.hex_03.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnifPreCAndCoordCorrespond
import Definitions.hex_7c.hex_16.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsLocalRingQuotientPow
import Definitions.hex_c3.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleIdentityIso
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_c8.hex_89.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdIso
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


