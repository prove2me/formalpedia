-- Prove2me | Definitions.hex_d1.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanonicalFamilyLocalInjectionsEqSamePoint
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanonicalFamilyLocalInjectionsEqSamePoint
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T03:06:21.023055+00:00
-- url     : https://prove2.me/theorems/d1370ab9-a43a-5eb5-8dad-30edf0b3cdfc
-- title:
--   Canonical Family Local Injections Eq Same Point
-- statement:
--   Definitions and structural lemmas for Canonical Family Local Injections Eq Same Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CanonicalFamilyLocalInjectionsEqSamePoint.lean

import Mathlib
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_77.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffPow
import Definitions.hex_3a.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanonicalFamilyBaseInjectionsAgreeStatement
import Definitions.hex_82.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalInjectionsAgreeCanonicalFamilyCoordinatesStatement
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


