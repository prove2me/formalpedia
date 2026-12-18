-- Prove2me | Definitions.hex_98.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantBundlePowEightIsoDetHodgePowFourStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantBundlePowEightIsoDetHodgePowFourStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-17T21:49:22.52957+00:00
-- url     : https://prove2.me/theorems/98cd48da-3cb2-5268-ae11-d9e49051ee69
-- title:
--   Theta Constant Bundle Pow Eight Iso Det Hodge Pow Four Statement
-- statement:
--   Definitions and structural lemmas for Theta Constant Bundle Pow Eight Iso Det Hodge Pow Four Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaConstantBundlePowEightIsoDetHodgePowFourStatement.lean

import Mathlib
import Definitions.hex_62.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantBundlePowEightIsoDetHodgePowFour
import Definitions.hex_9c.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifAlong
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.KeyEven
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open Classical


