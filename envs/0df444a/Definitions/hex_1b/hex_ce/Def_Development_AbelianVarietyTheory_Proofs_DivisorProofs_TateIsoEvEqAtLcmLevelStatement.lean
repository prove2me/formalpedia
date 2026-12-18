-- Prove2me | Definitions.hex_1b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateIsoEvEqAtLcmLevelStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateIsoEvEqAtLcmLevelStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-17T23:47:52.10412+00:00
-- url     : https://prove2.me/theorems/1bcea88e-d63a-5bf2-8cc0-4496a6cd2cf3
-- title:
--   Tate Iso Ev Eq At Lcm Level Statement
-- statement:
--   Definitions and structural lemmas for Tate Iso Ev Eq At Lcm Level Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateIsoEvEqAtLcmLevelStatement.lean

import Mathlib
import Definitions.hex_8a.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateIsoEvEqAtLcmLevel
import Mathlib
import Definitions.hex_dd.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltGraded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


