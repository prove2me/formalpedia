-- Prove2me | Definitions.hex_8e.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianSchemeOfGrpPullbackStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianSchemeOfGrpPullbackStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T00:19:47.685088+00:00
-- url     : https://prove2.me/theorems/8e0c6188-d666-5b41-b25e-a6543082119a
-- title:
--   Is Abelian Scheme Of Grp Pullback Statement
-- statement:
--   Definitions and structural lemmas for Is Abelian Scheme Of Grp Pullback Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsAbelianSchemeOfGrpPullbackStatement.lean

import Mathlib
import Definitions.hex_0a.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianSchemeOfGrpPullback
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


