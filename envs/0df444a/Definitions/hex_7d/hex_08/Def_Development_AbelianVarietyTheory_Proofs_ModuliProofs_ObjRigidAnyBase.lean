-- Prove2me | Definitions.hex_7d.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjRigidAnyBase
-- name    : Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjRigidAnyBase
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T08:56:47.620113+00:00
-- url     : https://prove2.me/theorems/7d0853b2-0bec-4e56-8c21-702705e85405
-- title:
--   Obj Rigid Any Base
-- statement:
--   Definitions and structural lemmas for Obj Rigid Any Base, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ObjRigidAnyBase.lean

import Mathlib
import Definitions.hex_b1.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FixTorsionOfForallGeometric
import Definitions.hex_55.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjIsAbelianSchemeDimRigidifiedSym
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
namespace GlobalTheory
end GlobalTheory


