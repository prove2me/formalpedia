-- Prove2me | Definitions.hex_03.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSmoothAverageLowestKTypeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSmoothAverageLowestKTypeStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T13:40:07.113177+00:00
-- url     : https://prove2.me/theorems/0379753c-9db1-585a-8acf-a8a6cf3a74bd
-- title:
--   Exists Smooth Average Lowest KType Statement
-- statement:
--   Definitions and structural lemmas for Exists Smooth Average Lowest KType Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsSmoothAverageLowestKTypeStatement.lean

import Mathlib
import Definitions.hex_0e.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSmoothAverageLowestKType
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_60.hex_7f.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_OrthonormalPlaceBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalPlaceBasis
open scoped InnerProductSpace ContDiff


