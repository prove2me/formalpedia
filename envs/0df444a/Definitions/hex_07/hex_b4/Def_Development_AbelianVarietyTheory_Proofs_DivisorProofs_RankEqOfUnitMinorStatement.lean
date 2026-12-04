-- Prove2me | Definitions.hex_07.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankEqOfUnitMinorStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankEqOfUnitMinorStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T17:06:29.111282+00:00
-- url     : https://prove2.me/theorems/07b48147-9eba-5692-ac1e-e5943d05c751
-- title:
--   Rank Eq Of Unit Minor Statement
-- statement:
--   Definitions and structural lemmas for Rank Eq Of Unit Minor Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RankEqOfUnitMinorStatement.lean

import Mathlib
import Definitions.hex_f8.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankEqOfUnitMinor
import Mathlib
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_08.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LastColsVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.SplitFlip ValuativeRel
open scoped Matrix
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL


