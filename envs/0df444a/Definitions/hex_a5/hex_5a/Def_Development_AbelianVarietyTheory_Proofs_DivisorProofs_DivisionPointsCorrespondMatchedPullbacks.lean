-- Prove2me | Definitions.hex_a5.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisionPointsCorrespondMatchedPullbacks
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisionPointsCorrespondMatchedPullbacks
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T00:52:58.722781+00:00
-- url     : https://prove2.me/theorems/a55afa00-e314-5ee3-9fcd-355d7a5fe75b
-- title:
--   Division Points Correspond Matched Pullbacks
-- statement:
--   Definitions and structural lemmas for Division Points Correspond Matched Pullbacks, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivisionPointsCorrespondMatchedPullbacks.lean

import Mathlib
import Definitions.hex_f7.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDivisionPointPairOverAlgClosedStatement
import Definitions.hex_c8.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPointTorusPartEqOfEquivSameLattice
import Definitions.hex_19.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExtId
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
namespace GlobalTheory.TInj
end GlobalTheory.TInj


