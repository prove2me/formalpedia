-- Prove2me | Definitions.hex_a1.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiUnitOnBasicOpenOfComesFromBaseStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiUnitOnBasicOpenOfComesFromBaseStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T01:05:32.319151+00:00
-- url     : https://prove2.me/theorems/a1e943b9-fe40-5dac-a976-85a92517df33
-- title:
--   Psi Unit On Basic Open Of Comes From Base Statement
-- statement:
--   Definitions and structural lemmas for Psi Unit On Basic Open Of Comes From Base Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PsiUnitOnBasicOpenOfComesFromBaseStatement.lean

import Mathlib
import Definitions.hex_e3.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiUnitOnBasicOpenOfComesFromBase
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
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart GlobalTheory.UCanon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


