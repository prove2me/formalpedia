-- Prove2me | Definitions.hex_50.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualNumberPointsPulledBackObjectFromBaseStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualNumberPointsPulledBackObjectFromBaseStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T00:34:34.066646+00:00
-- url     : https://prove2.me/theorems/5025029e-babe-5640-b7e0-e31fabeaef81
-- title:
--   Dual Number Points Pulled Back Object From Base Statement
-- statement:
--   Definitions and structural lemmas for Dual Number Points Pulled Back Object From Base Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualNumberPointsPulledBackObjectFromBaseStatement.lean

import Mathlib
import Definitions.hex_cd.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualNumberPointsPulledBackObjectFromBase
import Mathlib
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_f3.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfNsmulEqOfEqClosedPointDualNumbersStatement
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


