-- Prove2me | Definitions.hex_e7.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DescentTransitionDiagonalInclusionOverBaseStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DescentTransitionDiagonalInclusionOverBaseStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T08:36:56.34115+00:00
-- url     : https://prove2.me/theorems/e79b546f-be29-548c-b86c-a5c9a10fa9c6
-- title:
--   Descent Transition Diagonal Inclusion Over Base Statement
-- statement:
--   Definitions and structural lemmas for Descent Transition Diagonal Inclusion Over Base Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DescentTransitionDiagonalInclusionOverBaseStatement.lean

import Mathlib
import Definitions.hex_25.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DescentTransitionDiagonalInclusionOverBase
import Mathlib
import Definitions.hex_ab.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartSome
import Definitions.hex_dd.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDescentOfEqualisedProperCoverNormalStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum


