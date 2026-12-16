-- Prove2me | Definitions.hex_0e.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThickenedGroupEndomorphismTransitionCompatStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThickenedGroupEndomorphismTransitionCompatStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T02:58:49.920964+00:00
-- url     : https://prove2.me/theorems/0e71208e-c196-5db0-9527-ec9a378ce536
-- title:
--   Thickened Group Endomorphism Transition Compat Statement
-- statement:
--   Definitions and structural lemmas for Thickened Group Endomorphism Transition Compat Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThickenedGroupEndomorphismTransitionCompatStatement.lean

import Mathlib
import Definitions.hex_d6.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThickenedGroupEndomorphismTransitionCompat
import Definitions.hex_0c.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCoordEnd
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum.EndThick


