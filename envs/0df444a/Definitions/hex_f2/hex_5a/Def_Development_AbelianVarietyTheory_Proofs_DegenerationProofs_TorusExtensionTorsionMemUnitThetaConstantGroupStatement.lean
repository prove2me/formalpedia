-- Prove2me | Definitions.hex_f2.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusExtensionTorsionMemUnitThetaConstantGroupStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusExtensionTorsionMemUnitThetaConstantGroupStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T10:48:32.460309+00:00
-- url     : https://prove2.me/theorems/f25a3132-4b0c-5ff8-a541-b81eb401be2d
-- title:
--   Torus Extension Torsion Mem Unit Theta Constant Group Statement
-- statement:
--   Definitions and structural lemmas for Torus Extension Torsion Mem Unit Theta Constant Group Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/TorusExtensionTorsionMemUnitThetaConstantGroupStatement.lean

import Mathlib
import Definitions.hex_3c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusExtensionTorsionMemUnitThetaConstantGroup
import Definitions.hex_0e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsFrameIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.LN GlobalTheory.Ex GlobalTheory.OneBasis


