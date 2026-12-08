-- Prove2me | Definitions.hex_f6.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExpansionIndependentSectionsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExpansionIndependentSectionsStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-08T17:26:37.740422+00:00
-- url     : https://prove2.me/theorems/f6cbe7fe-50ae-55c4-a71e-36405ba2c35a
-- title:
--   Expansion Independent Sections Statement
-- statement:
--   Definitions and structural lemmas for Expansion Independent Sections Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExpansionIndependentSectionsStatement.lean

import Mathlib
import Definitions.hex_5e.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExpansionIndependentSections
import Definitions.hex_3f.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SvalUpSec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.LN GlobalTheory.TorRef GlobalTheory.IntegralCombination
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


