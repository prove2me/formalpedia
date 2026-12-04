-- Prove2me | Definitions.hex_f1.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitMinorStableIntegralGroup
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitMinorStableIntegralGroup
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T16:41:20.743003+00:00
-- url     : https://prove2.me/theorems/f195dcf9-2c14-595d-926a-ef1181d83112
-- title:
--   Unit Minor Stable Integral Group
-- statement:
--   Definitions and structural lemmas for Unit Minor Stable Integral Group, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitMinorStableIntegralGroup.lean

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
namespace GlobalTheory.UnitMinorStable
end GlobalTheory.UnitMinorStable


