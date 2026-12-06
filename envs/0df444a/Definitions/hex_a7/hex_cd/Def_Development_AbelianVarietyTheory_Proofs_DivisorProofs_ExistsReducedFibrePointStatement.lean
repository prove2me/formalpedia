-- Prove2me | Definitions.hex_a7.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsReducedFibrePointStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsReducedFibrePointStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-05T18:59:05.004317+00:00
-- url     : https://prove2.me/theorems/a7cdff93-660e-58a0-baf3-9c4aea180bde
-- title:
--   Exists Reduced Fibre Point Statement
-- statement:
--   Definitions and structural lemmas for Exists Reduced Fibre Point Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsReducedFibrePointStatement.lean

import Mathlib
import Definitions.hex_80.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsReducedFibrePoint
import Mathlib
import Definitions.hex_9f.hex_6e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SpecialFibreUnits
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.IndefiniteRowSideFullHecke.SpecialFibreUnits GlobalTheory.Cartier


