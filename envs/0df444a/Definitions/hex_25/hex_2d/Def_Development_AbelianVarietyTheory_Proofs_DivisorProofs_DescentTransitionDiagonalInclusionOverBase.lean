-- Prove2me | Definitions.hex_25.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DescentTransitionDiagonalInclusionOverBase
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DescentTransitionDiagonalInclusionOverBase
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T08:11:41.67318+00:00
-- url     : https://prove2.me/theorems/252d20ce-c7dc-592f-a1dd-44d2c666fffa
-- title:
--   Descent Transition Diagonal Inclusion Over Base
-- statement:
--   Definitions and structural lemmas for Descent Transition Diagonal Inclusion Over Base, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DescentTransitionDiagonalInclusionOverBase.lean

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
namespace GlobalTheory.Mum
end GlobalTheory.Mum


