-- Prove2me | Definitions.hex_31.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCocycleCorrectionSquareZeroIdealStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCocycleCorrectionSquareZeroIdealStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T09:39:02.230516+00:00
-- url     : https://prove2.me/theorems/31c2a96b-85de-5ddc-8eb8-408b4deeac3f
-- title:
--   Exists Cocycle Correction Square Zero Ideal Statement
-- statement:
--   Definitions and structural lemmas for Exists Cocycle Correction Square Zero Ideal Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCocycleCorrectionSquareZeroIdealStatement.lean

import Mathlib
import Definitions.hex_3e.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCocycleCorrectionSquareZeroIdeal
import Definitions.hex_47.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsThickId
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.Obs GlobalTheory.LBLift
attribute [local instance] Over.cartesianMonoidalCategory


