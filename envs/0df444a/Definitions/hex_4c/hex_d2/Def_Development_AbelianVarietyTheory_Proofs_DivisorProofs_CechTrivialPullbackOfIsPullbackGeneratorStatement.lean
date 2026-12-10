-- Prove2me | Definitions.hex_4c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechTrivialPullbackOfIsPullbackGeneratorStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechTrivialPullbackOfIsPullbackGeneratorStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-10T06:16:54.805263+00:00
-- url     : https://prove2.me/theorems/4cd22d73-76a6-5e1b-99f9-98bc597c8b5f
-- title:
--   Cech Trivial Pullback Of Is Pullback Generator Statement
-- statement:
--   Definitions and structural lemmas for Cech Trivial Pullback Of Is Pullback Generator Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CechTrivialPullbackOfIsPullbackGeneratorStatement.lean

import Mathlib
import Definitions.hex_0c.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechTrivialPullbackOfIsPullbackGenerator
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_29.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_RelativeAmpleness_RelAmpleAndKTrivIff
import Definitions.hex_24.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCharacter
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
open GlobalTheory.CharKer


