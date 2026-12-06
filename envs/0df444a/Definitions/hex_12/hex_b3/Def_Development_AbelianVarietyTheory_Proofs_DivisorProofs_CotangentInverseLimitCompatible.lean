-- Prove2me | Definitions.hex_12.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CotangentInverseLimitCompatible
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CotangentInverseLimitCompatible
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T05:54:20.951155+00:00
-- url     : https://prove2.me/theorems/12b3513c-1cd4-542e-ac8b-7628941909e4
-- title:
--   Cotangent Inverse Limit Compatible
-- statement:
--   Definitions and structural lemmas for Cotangent Inverse Limit Compatible, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CotangentInverseLimitCompatible.lean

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
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent)
open GlobalTheory.SqZeroPt GlobalTheory.PDivGroup GlobalTheory.DeRham
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.CompatLift
end GlobalTheory.CompatLift
namespace GlobalTheory.SqZeroPt
end GlobalTheory.SqZeroPt


