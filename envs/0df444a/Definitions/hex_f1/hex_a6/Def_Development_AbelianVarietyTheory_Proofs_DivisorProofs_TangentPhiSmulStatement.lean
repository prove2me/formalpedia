-- Prove2me | Definitions.hex_f1.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentPhiSmulStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentPhiSmulStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T05:56:01.045513+00:00
-- url     : https://prove2.me/theorems/f1a65da8-5789-5ed9-b8b8-53350acaafa2
-- title:
--   Tangent Phi Smul Statement
-- statement:
--   Definitions and structural lemmas for Tangent Phi Smul Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentPhiSmulStatement.lean

import Mathlib
import Definitions.hex_bf.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentPhiSmul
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


