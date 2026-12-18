-- Prove2me | Definitions.hex_fa.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualNumberTorsionSectionLiesOverSecondMapStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualNumberTorsionSectionLiesOverSecondMapStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T00:40:35.182295+00:00
-- url     : https://prove2.me/theorems/fa5ee211-4037-56bf-a369-10d3b2ea2d9f
-- title:
--   Dual Number Torsion Section Lies Over Second Map Statement
-- statement:
--   Definitions and structural lemmas for Dual Number Torsion Section Lies Over Second Map Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualNumberTorsionSectionLiesOverSecondMapStatement.lean

import Mathlib
import Definitions.hex_9a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualNumberTorsionSectionLiesOverSecondMap
import Mathlib
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_f3.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfNsmulEqOfEqClosedPointDualNumbersStatement
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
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


