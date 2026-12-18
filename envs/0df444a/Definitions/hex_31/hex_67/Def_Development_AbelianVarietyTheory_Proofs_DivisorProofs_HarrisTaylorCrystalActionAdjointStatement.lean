-- Prove2me | Definitions.hex_31.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorCrystalActionAdjointStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorCrystalActionAdjointStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-17T23:26:42.608212+00:00
-- url     : https://prove2.me/theorems/3167e03f-a61a-5968-89b8-5bc36e10f166
-- title:
--   Harris Taylor Crystal Action Adjoint Statement
-- statement:
--   Definitions and structural lemmas for Harris Taylor Crystal Action Adjoint Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorCrystalActionAdjointStatement.lean

import Mathlib
import Definitions.hex_03.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorCrystalActionAdjoint
import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrysActApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.UPel.Sm GlobalTheory.Cris GlobalTheory.DeRham


