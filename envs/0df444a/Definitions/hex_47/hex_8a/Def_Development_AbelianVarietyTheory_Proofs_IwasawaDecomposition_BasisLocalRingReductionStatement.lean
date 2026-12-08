-- Prove2me | Definitions.hex_47.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BasisLocalRingReductionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BasisLocalRingReductionStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-08T17:23:43.863584+00:00
-- url     : https://prove2.me/theorems/478a0d09-6718-55b9-a056-823b98fcadff
-- title:
--   Basis Local Ring Reduction Statement
-- statement:
--   Definitions and structural lemmas for Basis Local Ring Reduction Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BasisLocalRingReductionStatement.lean

import Mathlib
import Definitions.hex_05.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BasisLocalRingReduction
import Definitions.hex_4d.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinOfIsPull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LN GlobalTheory.TorRef


