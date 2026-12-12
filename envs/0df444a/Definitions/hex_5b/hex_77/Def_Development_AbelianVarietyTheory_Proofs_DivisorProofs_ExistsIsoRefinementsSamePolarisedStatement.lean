-- Prove2me | Definitions.hex_5b.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsoRefinementsSamePolarisedStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsoRefinementsSamePolarisedStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:43:35.647272+00:00
-- url     : https://prove2.me/theorems/5b7700ce-ace6-5714-8824-4d4cc0efec8f
-- title:
--   Exists Iso Refinements Same Polarised Statement
-- statement:
--   Definitions and structural lemmas for Exists Iso Refinements Same Polarised Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsoRefinementsSamePolarisedStatement.lean

import Mathlib
import Definitions.hex_02.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsoRefinementsSamePolarised
import Definitions.hex_e7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapsAtExpLeB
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


