-- Prove2me | Definitions.hex_ae.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClosedSubschemeAdditiveFamiliesAgreeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClosedSubschemeAdditiveFamiliesAgreeStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T21:49:52.676484+00:00
-- url     : https://prove2.me/theorems/ae64deb1-44ef-588c-9e2b-3e50e21be192
-- title:
--   Exists Closed Subscheme Additive Families Agree Statement
-- statement:
--   Definitions and structural lemmas for Exists Closed Subscheme Additive Families Agree Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsClosedSubschemeAdditiveFamiliesAgreeStatement.lean

import Mathlib
import Definitions.hex_99.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClosedSubschemeAdditiveFamiliesAgree
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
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


