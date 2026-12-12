-- Prove2me | Definitions.hex_cd.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteGeneratedSubringLocalisedBasicOpenStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteGeneratedSubringLocalisedBasicOpenStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:17:36.081419+00:00
-- url     : https://prove2.me/theorems/cd0226ea-0f66-563f-a40d-c1155ca7c14a
-- title:
--   Finite Generated Subring Localised Basic Open Statement
-- statement:
--   Definitions and structural lemmas for Finite Generated Subring Localised Basic Open Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteGeneratedSubringLocalisedBasicOpenStatement.lean

import Mathlib
import Definitions.hex_05.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteGeneratedSubringLocalisedBasicOpen
import Definitions.hex_3f.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinSubRange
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


