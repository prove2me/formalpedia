-- Prove2me | Definitions.hex_d8.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasDivisorOfForallCompleteDvrPoints
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasDivisorOfForallCompleteDvrPoints
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T09:49:39.222315+00:00
-- url     : https://prove2.me/theorems/d8ea113d-515a-5d59-b18b-bd752bc94f2f
-- title:
--   Has Divisor Of Forall Complete Dvr Points
-- statement:
--   Definitions and structural lemmas for Has Divisor Of Forall Complete Dvr Points, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasDivisorOfForallCompleteDvrPoints.lean

import Mathlib
import Definitions.hex_24.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SymTupOne
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_80.hex_22.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_MinSt2
import Definitions.hex_a7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSpecializesIsLocalization
import Definitions.hex_1a.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvdOfDvdInAllCompleteDVRNormalNoetherianStatement
import Definitions.hex_6e.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCdvrDominating
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZH GlobalTheory.UMin GlobalTheory.UPoinc GlobalTheory.Ex.OneGen
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.ValCmp
variable {k Ω : Type} [CommRing k] [Field Ω] [Algebra k Ω]
end GlobalTheory.ValCmp
namespace GlobalTheory.ValCmp
end GlobalTheory.ValCmp


