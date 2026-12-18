-- Prove2me | Definitions.hex_cb.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulEquivPoints
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulEquivPoints
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:13:21.184383+00:00
-- url     : https://prove2.me/theorems/cb3e3a3e-886d-5127-8e3a-49026035a132
-- title:
--   Exists Mul Equiv Points
-- statement:
--   Definitions and structural lemmas for Exists Mul Equiv Points, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMulEquivPoints.lean

import Mathlib
import Definitions.hex_8f.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LabExt
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_08.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SeriesFrame
import Definitions.hex_1d.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionIsoOfGroupPullbackGeneric
import Definitions.hex_c8.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGrpPullbackBaseChangeWithSquare
import Definitions.hex_60.hex_da.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PullQkSurjective
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
namespace GlobalTheory.Mum.LabMove
end GlobalTheory.Mum.LabMove
namespace GlobalTheory.Mum
end GlobalTheory.Mum


