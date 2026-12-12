-- Prove2me | Definitions.hex_29.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPullbackUniformisationCompIdPullbackStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPullbackUniformisationCompIdPullbackStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:17:37.867455+00:00
-- url     : https://prove2.me/theorems/290b326a-615a-5575-9c08-3974580ec315
-- title:
--   Is Pullback Uniformisation Comp Id Pullback Statement
-- statement:
--   Definitions and structural lemmas for Is Pullback Uniformisation Comp Id Pullback Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPullbackUniformisationCompIdPullbackStatement.lean

import Mathlib
import Definitions.hex_e4.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPullbackUniformisationCompIdPullback
import Definitions.hex_ac.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GalMap
import Definitions.hex_8c.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationDeterminedByDegenerationDataNormalStatement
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


