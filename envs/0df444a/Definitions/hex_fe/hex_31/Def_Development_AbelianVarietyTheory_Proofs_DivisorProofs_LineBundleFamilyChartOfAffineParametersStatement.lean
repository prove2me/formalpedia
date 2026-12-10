-- Prove2me | Definitions.hex_fe.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleFamilyChartOfAffineParametersStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleFamilyChartOfAffineParametersStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T08:44:38.878286+00:00
-- url     : https://prove2.me/theorems/fe31592c-030b-5299-adb4-babcc2df1921
-- title:
--   Line Bundle Family Chart Of Affine Parameters Statement
-- statement:
--   Definitions and structural lemmas for Line Bundle Family Chart Of Affine Parameters Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineBundleFamilyChartOfAffineParametersStatement.lean

import Mathlib
import Definitions.hex_3d.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleFamilyChartOfAffineParameters
import Mathlib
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


