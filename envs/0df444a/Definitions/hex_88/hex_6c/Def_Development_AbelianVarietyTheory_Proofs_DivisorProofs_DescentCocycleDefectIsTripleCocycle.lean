-- Prove2me | Definitions.hex_88.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DescentCocycleDefectIsTripleCocycle
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DescentCocycleDefectIsTripleCocycle
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-11T05:44:25.064545+00:00
-- url     : https://prove2.me/theorems/886c5581-b9d3-5b0f-ad0c-624f0d05dee4
-- title:
--   Descent Cocycle Defect Is Triple Cocycle
-- statement:
--   Definitions and structural lemmas for Descent Cocycle Defect Is Triple Cocycle, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DescentCocycleDefectIsTripleCocycle.lean

import Mathlib
import Definitions.hex_e4.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrpPullbackId
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PolRoot
open GlobalTheory.LBDescent GlobalTheory.DescNorm
namespace GlobalTheory.PolRoot
end GlobalTheory.PolRoot


