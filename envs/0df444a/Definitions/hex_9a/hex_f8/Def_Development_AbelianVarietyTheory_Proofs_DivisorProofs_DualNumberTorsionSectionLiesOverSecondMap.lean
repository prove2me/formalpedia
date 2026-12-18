-- Prove2me | Definitions.hex_9a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualNumberTorsionSectionLiesOverSecondMap
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualNumberTorsionSectionLiesOverSecondMap
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T00:32:04.847039+00:00
-- url     : https://prove2.me/theorems/9af87d91-fe7a-5cab-8ec0-ef25dad2fa11
-- title:
--   Dual Number Torsion Section Lies Over Second Map
-- statement:
--   Definitions and structural lemmas for Dual Number Torsion Section Lies Over Second Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualNumberTorsionSectionLiesOverSecondMap.lean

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
noncomputable section
namespace GlobalTheory.UCanon
end GlobalTheory.UCanon


