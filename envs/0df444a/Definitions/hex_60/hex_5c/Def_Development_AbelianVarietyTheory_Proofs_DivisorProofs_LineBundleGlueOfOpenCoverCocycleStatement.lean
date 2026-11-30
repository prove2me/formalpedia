-- Prove2me | Definitions.hex_60.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleGlueOfOpenCoverCocycleStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleGlueOfOpenCoverCocycleStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T09:57:43.740145+00:00
-- url     : https://prove2.me/theorems/605c81b8-de91-4025-970e-9716bd7e9594
-- title:
--   Line Bundle Glue Of Open Cover Cocycle Statement
-- statement:
--   Definitions and structural lemmas for Line Bundle Glue Of Open Cover Cocycle Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineBundleGlueOfOpenCoverCocycleStatement.lean

import Mathlib
import Definitions.hex_ba.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleGlueOfOpenCoverCocycle
import Definitions.hex_10.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WhiskerLeftEqLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon GlobalTheory.PicGlue Opposite
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


