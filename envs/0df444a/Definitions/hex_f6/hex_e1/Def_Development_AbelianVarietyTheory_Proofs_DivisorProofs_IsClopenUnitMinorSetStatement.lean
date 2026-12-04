-- Prove2me | Definitions.hex_f6.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClopenUnitMinorSetStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClopenUnitMinorSetStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T17:06:11.21308+00:00
-- url     : https://prove2.me/theorems/f6e1f55d-b46d-5d71-9858-8278838062ed
-- title:
--   Is Clopen Unit Minor Set Statement
-- statement:
--   Definitions and structural lemmas for Is Clopen Unit Minor Set Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsClopenUnitMinorSetStatement.lean

import Mathlib
import Definitions.hex_9a.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClopenUnitMinorSet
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


