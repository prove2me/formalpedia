-- Prove2me | Definitions.hex_2f.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianThickeningHomEqOfEqOnOpen
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianThickeningHomEqOfEqOnOpen
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:24:48.706277+00:00
-- url     : https://prove2.me/theorems/2f675634-9571-5a4b-b7f0-7f2468a73d5a
-- title:
--   Semi Abelian Thickening Hom Eq Of Eq On Open
-- statement:
--   Definitions and structural lemmas for Semi Abelian Thickening Hom Eq Of Eq On Open, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemiAbelianThickeningHomEqOfEqOnOpen.lean

import Mathlib
import Definitions.hex_48.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalEnd
import Definitions.hex_de.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecRatioEqRefl
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_75.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatOpenPartGroupSchemeProductMap
import Definitions.hex_f8.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurjectiveOpenPartProductMapIrreducibleFibres
import Definitions.hex_d1.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleSpaceFibreSemiAbelianFieldPoint
import Definitions.hex_b5.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SABBaseChangeSt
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
namespace GlobalTheory.MumAgree
end GlobalTheory.MumAgree


