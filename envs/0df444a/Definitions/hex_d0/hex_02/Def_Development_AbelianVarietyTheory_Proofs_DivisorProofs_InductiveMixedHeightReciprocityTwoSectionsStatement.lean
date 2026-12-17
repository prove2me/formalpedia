-- Prove2me | Definitions.hex_d0.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InductiveMixedHeightReciprocityTwoSectionsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_InductiveMixedHeightReciprocityTwoSectionsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T13:34:38.545679+00:00
-- url     : https://prove2.me/theorems/d002000d-8b8f-55e0-9111-f5a41de3e5bd
-- title:
--   Inductive Mixed Height Reciprocity Two Sections Statement
-- statement:
--   Definitions and structural lemmas for Inductive Mixed Height Reciprocity Two Sections Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InductiveMixedHeightReciprocityTwoSectionsStatement.lean

import Mathlib
import Definitions.hex_15.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InductiveMixedHeightReciprocityTwoSections
import Definitions.hex_81.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAmbOfIsArithVar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt GlobalTheory.MixHt


