-- Prove2me | Definitions.hex_45.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UpperTriangularSignFormDiagonalUnimodular
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UpperTriangularSignFormDiagonalUnimodular
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T10:00:05.576837+00:00
-- url     : https://prove2.me/theorems/45a34162-2e0e-4c73-9956-cd93f274455e
-- title:
--   Upper Triangular Sign Form Diagonal Unimodular
-- statement:
--   Definitions and structural lemmas for Upper Triangular Sign Form Diagonal Unimodular, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UpperTriangularSignFormDiagonalUnimodular.lean

import Mathlib
import Definitions.hex_94.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitDetOfIsOrth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Filter Topology GlobalTheory.SUVol GlobalTheory.RiemConst ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates GlobalTheory.TorusFrame
open scoped ENNReal


