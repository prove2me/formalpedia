-- Prove2me | Definitions.hex_17.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMetricChernFlat
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMetricChernFlat
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T13:20:27.659757+00:00
-- url     : https://prove2.me/theorems/173ffa93-6339-58c0-983c-d5652726e4ff
-- title:
--   Theta Metric Chern Flat
-- statement:
--   Definitions and structural lemmas for Theta Metric Chern Flat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaMetricChernFlat.lean

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_fd.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReQuad
import Definitions.hex_b8.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFactorNormInvarianceStatement
import Definitions.hex_53.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodQuadraticFormsSmoothStatement
import Definitions.hex_40.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuadraticFormFderivComplexStatement
import Definitions.hex_5f.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernFlatOfQuadraticDerivativeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.ThetaMet
open scoped Real ContDiff
namespace GlobalTheory.ThetaMet
end GlobalTheory.ThetaMet


