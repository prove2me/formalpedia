-- Prove2me | Definitions.hex_40.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KaehlerAffineOpenFiniteProjectiveRankStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_KaehlerAffineOpenFiniteProjectiveRankStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T15:07:52.222229+00:00
-- url     : https://prove2.me/theorems/40c169a1-b7bd-5df4-8ba1-48dfcab9aba9
-- title:
--   Kaehler Affine Open Finite Projective Rank Statement
-- statement:
--   Definitions and structural lemmas for Kaehler Affine Open Finite Projective Rank Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KaehlerAffineOpenFiniteProjectiveRankStatement.lean

import Mathlib
import Definitions.hex_1f.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KaehlerAffineOpenFiniteProjectiveRank
import Definitions.hex_de.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechDR GlobalTheory.CechPer
attribute [local instance] Over.cartesianMonoidalCategory


