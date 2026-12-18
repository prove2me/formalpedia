-- Prove2me | Definitions.hex_7c.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanonicalFamilyBaseValueMemDescendedPoint
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanonicalFamilyBaseValueMemDescendedPoint
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T01:32:48.747241+00:00
-- url     : https://prove2.me/theorems/7c4a947d-e514-52bc-8f52-0f0252b58b9c
-- title:
--   Canonical Family Base Value Mem Descended Point
-- statement:
--   Definitions and structural lemmas for Canonical Family Base Value Mem Descended Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CanonicalFamilyBaseValueMemDescendedPoint.lean

import Mathlib
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_3c.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSubfieldOfForallRingEquivFixedOfIsAlgClosedAlStatement
import Definitions.hex_74.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShimuraObjectPullbackCompCancelStatement
import Definitions.hex_4e.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsObjMapFixingDescendedPointsSubfieldStatement
import Definitions.hex_03.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PulledLowerObjectGroupIdentificationStatement
import Definitions.hex_cc.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PulledLowerObjectDescendsWithPointsSubfieldStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart GlobalTheory.UCanon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.UCanon.BaseDescent
end GlobalTheory.UCanon.BaseDescent


