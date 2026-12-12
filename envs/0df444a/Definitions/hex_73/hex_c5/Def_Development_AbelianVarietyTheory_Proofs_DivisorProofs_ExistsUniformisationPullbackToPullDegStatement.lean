-- Prove2me | Definitions.hex_73.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformisationPullbackToPullDegStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformisationPullbackToPullDegStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:24:27.642324+00:00
-- url     : https://prove2.me/theorems/73c5478e-1bf2-5a9c-ac06-acfcdb7481df
-- title:
--   Exists Uniformisation Pullback To Pull Deg Statement
-- statement:
--   Definitions and structural lemmas for Exists Uniformisation Pullback To Pull Deg Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniformisationPullbackToPullDegStatement.lean

import Mathlib
import Definitions.hex_c9.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformisationPullbackToPullDeg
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


