-- Prove2me | Definitions.hex_10.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentPhiNaturalityLinearStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentPhiNaturalityLinearStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T05:55:31.85101+00:00
-- url     : https://prove2.me/theorems/1072d8d4-76e0-55fe-84d5-8d0c4e64ae49
-- title:
--   Tangent Phi Naturality Linear Statement
-- statement:
--   Definitions and structural lemmas for Tangent Phi Naturality Linear Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentPhiNaturalityLinearStatement.lean

import Mathlib
import Definitions.hex_38.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentPhiNaturalityLinear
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


