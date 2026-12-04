-- Prove2me | Definitions.hex_c5.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableDetPowIndicatorIntegerGl
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableDetPowIndicatorIntegerGl
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T16:44:51.281491+00:00
-- url     : https://prove2.me/theorems/c5e3f3dd-15dd-5d1f-bac5-78f0afc3c079
-- title:
--   Integrable Det Pow Indicator Integer Gl
-- statement:
--   Definitions and structural lemmas for Integrable Det Pow Indicator Integer Gl, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegrableDetPowIndicatorIntegerGl.lean

import Mathlib
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_cc.hex_15.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ScaledIntegerPeriodic
import Definitions.hex_4a.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableHaarVolOfLintegral
import Definitions.hex_8e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralDetPowIntegerMatricesFiniteStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.KSplit Classical
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL
noncomputable section
namespace GlobalTheory.GJTransfer
end GlobalTheory.GJTransfer


