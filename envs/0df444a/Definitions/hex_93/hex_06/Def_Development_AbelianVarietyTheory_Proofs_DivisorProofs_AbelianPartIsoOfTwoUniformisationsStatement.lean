-- Prove2me | Definitions.hex_93.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianPartIsoOfTwoUniformisationsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianPartIsoOfTwoUniformisationsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:46:47.74247+00:00
-- url     : https://prove2.me/theorems/9306f145-f7a5-5c46-a64c-f12bab3d9ea0
-- title:
--   Abelian Part Iso Of Two Uniformisations Statement
-- statement:
--   Definitions and structural lemmas for Abelian Part Iso Of Two Uniformisations Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianPartIsoOfTwoUniformisationsStatement.lean

import Mathlib
import Definitions.hex_2d.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianPartIsoOfTwoUniformisations
import Definitions.hex_e7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapsAtExpLeB
import Definitions.hex_6f.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnifPreCharacterGroupIso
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


