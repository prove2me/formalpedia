-- Prove2me | Definitions.hex_38.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftGeometricPointOverClosedFibre
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftGeometricPointOverClosedFibre
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T17:50:33.860978+00:00
-- url     : https://prove2.me/theorems/38b27712-1873-555b-b4c1-53e81722059f
-- title:
--   Lift Geometric Point Over Closed Fibre
-- statement:
--   Definitions and structural lemmas for Lift Geometric Point Over Closed Fibre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftGeometricPointOverClosedFibre.lean

import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_5f.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLiftFieldExtStatement
import Definitions.hex_b5.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalPointOfPointOverFieldExtensionStatement
import Definitions.hex_70.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfCompEqOfConnectedSpacePullbackStatement
import Definitions.hex_fc.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectedSpacePullbackOfCompSurjectiveStatement
import Definitions.hex_a1.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectedSpacePullbackRestrictOpenContainingFibrStatement
import Definitions.hex_71.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricFibreProjEmbeddingFixedGroupConnectedStatement
import Definitions.hex_02.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectedSpaceClosedFibreModificationFieldExtensStatement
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


