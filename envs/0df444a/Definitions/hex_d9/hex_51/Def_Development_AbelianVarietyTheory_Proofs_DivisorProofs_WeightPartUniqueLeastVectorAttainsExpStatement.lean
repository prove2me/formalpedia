-- Prove2me | Definitions.hex_d9.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightPartUniqueLeastVectorAttainsExpStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightPartUniqueLeastVectorAttainsExpStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T02:57:54.839702+00:00
-- url     : https://prove2.me/theorems/d95122d5-d3bb-5b7a-bcb7-b3ab8c023a09
-- title:
--   Weight Part Unique Least Vector Attains Exp Statement
-- statement:
--   Definitions and structural lemmas for Weight Part Unique Least Vector Attains Exp Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightPartUniqueLeastVectorAttainsExpStatement.lean

import Mathlib
import Definitions.hex_a3.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightPartUniqueLeastVectorAttainsExp
import Definitions.hex_b3.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WtChar
import Definitions.hex_cf.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GalLab
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc
attribute [local instance] Over.cartesianMonoidalCategory


