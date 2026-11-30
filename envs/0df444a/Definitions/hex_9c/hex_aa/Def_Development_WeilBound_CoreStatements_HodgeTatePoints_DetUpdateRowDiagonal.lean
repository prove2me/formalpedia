-- Prove2me | Definitions.hex_9c.hex_aa.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_DetUpdateRowDiagonal
-- name    : Development_WeilBound_CoreStatements_HodgeTatePoints_DetUpdateRowDiagonal
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T09:12:06.931918+00:00
-- url     : https://prove2.me/theorems/9caa486a-9b62-4b99-b87f-777acb6c86c2
-- title:
--   Det Update Row Diagonal
-- statement:
--   Definitions and structural lemmas for Det Update Row Diagonal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/DetUpdateRowDiagonal.lean

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_2c.hex_20.Def_ReciprocityTheory_DualLattices_MemOfSumSingleEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
namespace PositivityTheory.HtPt.Rh
end PositivityTheory.HtPt.Rh


