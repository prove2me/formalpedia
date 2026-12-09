-- Prove2me | Definitions.hex_72.hex_08.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniformizationSectionExpansionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniformizationSectionExpansionStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-09T17:54:01.239205+00:00
-- url     : https://prove2.me/theorems/72084fe7-0325-53da-869a-3dfb2d7ed042
-- title:
--   Uniformization Section Expansion Statement
-- statement:
--   Definitions and structural lemmas for Uniformization Section Expansion Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UniformizationSectionExpansionStatement.lean

import Mathlib
import Definitions.hex_f9.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniformizationSectionExpansion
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


