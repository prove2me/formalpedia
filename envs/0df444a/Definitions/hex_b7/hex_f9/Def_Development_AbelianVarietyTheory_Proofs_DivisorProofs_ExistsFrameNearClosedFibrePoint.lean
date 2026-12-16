-- Prove2me | Definitions.hex_b7.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameNearClosedFibrePoint
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameNearClosedFibrePoint
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T05:34:23.304317+00:00
-- url     : https://prove2.me/theorems/b7f9ddf8-4dd6-51e4-9898-0e2bcc16e5c0
-- title:
--   Exists Frame Near Closed Fibre Point
-- statement:
--   Definitions and structural lemmas for Exists Frame Near Closed Fibre Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFrameNearClosedFibrePoint.lean

import Mathlib
import Definitions.hex_44.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecCarried
import Definitions.hex_2c.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameCarriedAlong
import Definitions.hex_d3.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameBundleNearClosedPointFiniteEtaleExtStatement
import Definitions.hex_33.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameCarriedDescendFiniteEtaleExtensionStatement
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
noncomputable section
namespace GlobalTheory.Mum
end GlobalTheory.Mum


