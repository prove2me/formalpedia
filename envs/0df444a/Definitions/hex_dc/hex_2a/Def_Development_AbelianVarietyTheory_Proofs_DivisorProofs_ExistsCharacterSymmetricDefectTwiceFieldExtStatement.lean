-- Prove2me | Definitions.hex_dc.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCharacterSymmetricDefectTwiceFieldExtStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCharacterSymmetricDefectTwiceFieldExtStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:35:16.1088+00:00
-- url     : https://prove2.me/theorems/dc2abb0b-edc2-5423-a0f5-c0715a5d5213
-- title:
--   Exists Character Symmetric Defect Twice Field Ext Statement
-- statement:
--   Definitions and structural lemmas for Exists Character Symmetric Defect Twice Field Ext Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCharacterSymmetricDefectTwiceFieldExtStatement.lean

import Mathlib
import Definitions.hex_ee.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCharacterSymmetricDefectTwiceFieldExt
import Mathlib
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_7f.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueTorusCompat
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


