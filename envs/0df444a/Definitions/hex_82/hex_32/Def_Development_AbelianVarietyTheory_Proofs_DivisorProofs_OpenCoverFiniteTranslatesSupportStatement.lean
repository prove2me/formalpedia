-- Prove2me | Definitions.hex_82.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OpenCoverFiniteTranslatesSupportStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_OpenCoverFiniteTranslatesSupportStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T17:14:01.537484+00:00
-- url     : https://prove2.me/theorems/8232675b-372b-5305-9fc9-2130f3eb06c8
-- title:
--   Open Cover Finite Translates Support Statement
-- statement:
--   Definitions and structural lemmas for Open Cover Finite Translates Support Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OpenCoverFiniteTranslatesSupportStatement.lean

import Mathlib
import Definitions.hex_a0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OpenCoverFiniteTranslatesSupport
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


