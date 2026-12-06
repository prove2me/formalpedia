-- Prove2me | Definitions.hex_4f.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentPhiNaturalityFamily
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentPhiNaturalityFamily
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T05:53:11.684769+00:00
-- url     : https://prove2.me/theorems/4fb13689-b4a0-5d40-93a4-0b9a3074b4dd
-- title:
--   Tangent Phi Naturality Family
-- statement:
--   Definitions and structural lemmas for Tangent Phi Naturality Family, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentPhiNaturalityFamily.lean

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
set_option autoImplicit false
namespace GlobalTheory.LieKer
end GlobalTheory.LieKer
namespace GlobalTheory.LieKer
open GlobalTheory.PDiv
end GlobalTheory.LieKer


