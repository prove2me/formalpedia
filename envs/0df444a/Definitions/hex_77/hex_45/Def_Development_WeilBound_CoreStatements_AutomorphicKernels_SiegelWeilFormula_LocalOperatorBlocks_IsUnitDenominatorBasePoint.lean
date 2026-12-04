-- Prove2me | Definitions.hex_77.hex_45.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_IsUnitDenominatorBasePoint
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_IsUnitDenominatorBasePoint
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T01:56:22.972085+00:00
-- url     : https://prove2.me/theorems/7745a317-44a4-5a6e-8daa-d6e9c9192d84
-- title:
--   Is Unit Denominator Base Point
-- statement:
--   Definitions and structural lemmas for Is Unit Denominator Base Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalOperatorBlocks/IsUnitDenominatorBasePoint.lean

import Definitions.hex_d8.hex_93.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_UnitDetOfUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix
open MeasureTheory PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula
namespace PositivityTheory.SiegelWeilFormula.KLI
variable {m n : ℕ}
open Complex
end PositivityTheory.SiegelWeilFormula.KLI
end


