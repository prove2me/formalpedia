-- Prove2me | Definitions.hex_68.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCarriedFrameOffClosedFibre
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCarriedFrameOffClosedFibre
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T02:27:55.050739+00:00
-- url     : https://prove2.me/theorems/6859474c-b3ee-5765-9d17-2b603a5e22b1
-- title:
--   Exists Carried Frame Off Closed Fibre
-- statement:
--   Definitions and structural lemmas for Exists Carried Frame Off Closed Fibre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCarriedFrameOffClosedFibre.lean

import Mathlib
import Definitions.hex_bc.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecCarriedOver
import Definitions.hex_b9.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationBundleRigidLinearisationsSameLocalStatement
import Definitions.hex_29.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleFrameOfSectionUnitsOnClosedFibreStatement
import Definitions.hex_bc.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCarriedSectionOffClosedFibreStatement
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
namespace GlobalTheory.Mum
end GlobalTheory.Mum


