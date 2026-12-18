-- Prove2me | Definitions.hex_e4.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowLeftOfIsGrpPullback
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowLeftOfIsGrpPullback
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T00:21:57.028069+00:00
-- url     : https://prove2.me/theorems/e4407aea-756b-53ae-950e-8067b188a69d
-- title:
--   Pow Left Of Is Grp Pullback
-- statement:
--   Definitions and structural lemmas for Pow Left Of Is Grp Pullback, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowLeftOfIsGrpPullback.lean

import Mathlib
import Definitions.hex_54.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniversalAbelianSchemeTorsionRationalFieldPoint
import Definitions.hex_05.hex_42.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPeriodGens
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
namespace GlobalTheory.FamTorsion
end GlobalTheory.FamTorsion


