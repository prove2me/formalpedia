-- Prove2me | Definitions.hex_c1.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftingResult
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftingResult
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:50:57.285998+00:00
-- url     : https://prove2.me/theorems/c1656b87-79f4-5e58-a2ff-eb53a23578ee
-- title:
--   Lifting Result
-- statement:
--   Definitions and structural lemmas for Lifting Result, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftingResult.lean

import Mathlib
import Definitions.hex_5b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsWeilChar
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
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HalfGeo
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.HalfGeo
end GlobalTheory.HalfGeo


