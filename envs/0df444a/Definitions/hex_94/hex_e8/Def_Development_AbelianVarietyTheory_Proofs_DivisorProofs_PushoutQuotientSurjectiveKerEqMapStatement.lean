-- Prove2me | Definitions.hex_94.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PushoutQuotientSurjectiveKerEqMapStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PushoutQuotientSurjectiveKerEqMapStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T10:07:57.12582+00:00
-- url     : https://prove2.me/theorems/94e8645a-12b6-56ad-b3c7-150643dca10e
-- title:
--   Pushout Quotient Surjective Ker Eq Map Statement
-- statement:
--   Definitions and structural lemmas for Pushout Quotient Surjective Ker Eq Map Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PushoutQuotientSurjectiveKerEqMapStatement.lean

import Mathlib
import Definitions.hex_0d.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PushoutQuotientSurjectiveKerEqMap
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_3f.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitsPatch
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


