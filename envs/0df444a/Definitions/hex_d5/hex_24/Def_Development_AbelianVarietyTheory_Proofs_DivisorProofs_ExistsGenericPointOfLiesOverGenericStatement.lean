-- Prove2me | Definitions.hex_d5.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenericPointOfLiesOverGenericStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenericPointOfLiesOverGenericStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-14T05:46:10.331539+00:00
-- url     : https://prove2.me/theorems/d5240dae-15f5-57f6-b66d-ca82d3f9f3fb
-- title:
--   Exists Generic Point Of Lies Over Generic Statement
-- statement:
--   Definitions and structural lemmas for Exists Generic Point Of Lies Over Generic Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGenericPointOfLiesOverGenericStatement.lean

import Mathlib
import Definitions.hex_7a.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenericPointOfLiesOverGeneric
import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_e6.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsModificationClosureOfGraphStatement
import Definitions.hex_1a.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsAbelianSchemeAway
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_08.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveModel
import Definitions.hex_89.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RangeSubsetAbLocusOfIsProper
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
open Classical


