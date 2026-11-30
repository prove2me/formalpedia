-- Prove2me | Definitions.hex_a5.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegralUnipotentLiftAntidiagonalStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegralUnipotentLiftAntidiagonalStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T15:08:07.410058+00:00
-- url     : https://prove2.me/theorems/a54aa263-224e-4297-b608-585f5394bf3e
-- title:
--   Exists Integral Unipotent Lift Antidiagonal Statement
-- statement:
--   Definitions and structural lemmas for Exists Integral Unipotent Lift Antidiagonal Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsIntegralUnipotentLiftAntidiagonalStatement.lean

import Mathlib
import Definitions.hex_33.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegralUnipotentLiftAntidiagonal
import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
import Definitions.hex_ac.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowEmbeddingMemIntegralOrthogonalGroupStatement
import Definitions.hex_09.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowIsometryEntriesInModelCoordinatesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN
open scoped TensorProduct ENNReal nonZeroDivisors


