-- Prove2me | Definitions.hex_7a.hex_b2.Def_Development_AutomorphicArithmetic_DivisorFrames_ComplexPointsDenseOpen
-- name    : Development_AutomorphicArithmetic_DivisorFrames_ComplexPointsDenseOpen
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T18:35:31.875599+00:00
-- url     : https://prove2.me/theorems/7ab297fa-e837-5d44-9a7f-42a8c3672b90
-- title:
--   Complex Points Dense Open
-- statement:
--   Definitions and structural lemmas for Complex Points Dense Open, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ComplexPointsDenseOpen.lean

import Mathlib
import Definitions.hex_31.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsClosedImmersionGenericPoint
import Definitions.hex_33.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ComplexPointsNonemptyDenseVariety
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
section
open TopologicalSpace GlobalTheory.CxPts
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open scoped TensorProduct Topology GlobalTheory.AffinePoints
end


