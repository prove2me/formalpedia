-- Prove2me | Definitions.hex_2c.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentPhiNaturalityPairStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentPhiNaturalityPairStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T05:56:21.476774+00:00
-- url     : https://prove2.me/theorems/2c419ea1-7cad-52af-bd09-3bb9e3d82a56
-- title:
--   Tangent Phi Naturality Pair Statement
-- statement:
--   Definitions and structural lemmas for Tangent Phi Naturality Pair Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentPhiNaturalityPairStatement.lean

import Mathlib
import Definitions.hex_03.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentPhiNaturalityPair
import Mathlib
import Definitions.hex_f0.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiCompactZeroSec
import Definitions.hex_e6.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoToBidualOfLocalFrames
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent)
open GlobalTheory.SqZeroPt GlobalTheory.PDivGroup GlobalTheory.DeRham
attribute [local instance] Over.cartesianMonoidalCategory


