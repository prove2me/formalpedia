-- Prove2me | Definitions.hex_51.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedGroupEndomorphismUniqueOfThickeningAcStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedGroupEndomorphismUniqueOfThickeningAcStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:22:50.906105+00:00
-- url     : https://prove2.me/theorems/51b33e47-05f2-502d-8904-0ca6456ca5e2
-- title:
--   Uniformised Group Endomorphism Unique Of Thickening Ac Statement
-- statement:
--   Definitions and structural lemmas for Uniformised Group Endomorphism Unique Of Thickening Ac Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformisedGroupEndomorphismUniqueOfThickeningAcStatement.lean

import Mathlib
import Definitions.hex_33.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedGroupEndomorphismUniqueOfThickeningAc
import Definitions.hex_3a.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusEndOfPadd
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


