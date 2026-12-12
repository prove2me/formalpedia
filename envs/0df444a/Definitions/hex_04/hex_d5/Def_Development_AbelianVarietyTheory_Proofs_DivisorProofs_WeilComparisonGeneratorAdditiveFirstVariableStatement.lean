-- Prove2me | Definitions.hex_04.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilComparisonGeneratorAdditiveFirstVariableStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilComparisonGeneratorAdditiveFirstVariableStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:07:32.071219+00:00
-- url     : https://prove2.me/theorems/04d580f9-c775-5165-93bf-21b0bcf120dc
-- title:
--   Weil Comparison Generator Additive First Variable Statement
-- statement:
--   Definitions and structural lemmas for Weil Comparison Generator Additive First Variable Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilComparisonGeneratorAdditiveFirstVariableStatement.lean

import Mathlib
import Definitions.hex_1d.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilComparisonGeneratorAdditiveFirstVariable
import Definitions.hex_be.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmpL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.Mum GlobalTheory.Mum.Two GlobalTheory.Mum.Two.WeilCmp


