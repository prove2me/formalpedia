-- Prove2me | Definitions.hex_3c.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSubfieldOfForallRingEquivFixedOfIsAlgClosedAlStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSubfieldOfForallRingEquivFixedOfIsAlgClosedAlStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T01:04:15.829582+00:00
-- url     : https://prove2.me/theorems/3cacd6ca-b075-5991-b22e-43248a438ef9
-- title:
--   Mem Subfield Of Forall Ring Equiv Fixed Of Is Alg Closed Al Statement
-- statement:
--   Definitions and structural lemmas for Mem Subfield Of Forall Ring Equiv Fixed Of Is Alg Closed Al Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemSubfieldOfForallRingEquivFixedOfIsAlgClosedAlStatement.lean

import Mathlib
import Definitions.hex_88.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSubfieldOfForallRingEquivFixedOfIsAlgClosedAl
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart GlobalTheory.UCanon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


