-- Prove2me | Definitions.hex_b4.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelAmpleOfMumfordBundleIsoUniversalStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelAmpleOfMumfordBundleIsoUniversalStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:20:03.112488+00:00
-- url     : https://prove2.me/theorems/b46c1639-17dc-5c8b-b0b1-2cfe56aff780
-- title:
--   Rel Ample Of Mumford Bundle Iso Universal Statement
-- statement:
--   Definitions and structural lemmas for Rel Ample Of Mumford Bundle Iso Universal Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelAmpleOfMumfordBundleIsoUniversalStatement.lean

import Mathlib
import Definitions.hex_04.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelAmpleOfMumfordBundleIsoUniversal
import Definitions.hex_f8.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRigLBCubical
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.ZM


