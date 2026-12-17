-- Prove2me | Definitions.hex_cf.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMumfordFormalSectionCoefficientFamilyStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMumfordFormalSectionCoefficientFamilyStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T00:32:44.601865+00:00
-- url     : https://prove2.me/theorems/cfa6ca4f-d6ab-52b5-a638-e3c0ea73278b
-- title:
--   Exists Mumford Formal Section Coefficient Family Statement
-- statement:
--   Definitions and structural lemmas for Exists Mumford Formal Section Coefficient Family Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMumfordFormalSectionCoefficientFamilyStatement.lean

import Mathlib
import Definitions.hex_78.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMumfordFormalSectionCoefficientFamily
import Definitions.hex_ed.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsToricRankOneBis
import Definitions.hex_d0.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonzeroAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum GlobalTheory.TwFam


