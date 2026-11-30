-- Prove2me | Definitions.hex_3e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalCuspidalIsometricIntertwinersStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalCuspidalIsometricIntertwinersStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T19:44:38.495125+00:00
-- url     : https://prove2.me/theorems/3e3672ce-d068-5519-b069-0026e2a8455e
-- title:
--   Exists Orthonormal Cuspidal Isometric Intertwiners Statement
-- statement:
--   Definitions and structural lemmas for Exists Orthonormal Cuspidal Isometric Intertwiners Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsOrthonormalCuspidalIsometricIntertwinersStatement.lean

import Mathlib
import Definitions.hex_be.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalCuspidalIsometricIntertwiners
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_bf.hex_f5.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_CuspidalFrames
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ContDiff


