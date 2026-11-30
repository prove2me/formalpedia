-- Prove2me | Definitions.hex_73.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralEqOfQuotientMeasuresBesselUnitary
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralEqOfQuotientMeasuresBesselUnitary
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T13:04:09.57051+00:00
-- url     : https://prove2.me/theorems/73981a3b-a338-54fa-8bff-a2e2c69cb47b
-- title:
--   Integral Eq Of Quotient Measures Bessel Unitary
-- statement:
--   Definitions and structural lemmas for Integral Eq Of Quotient Measures Bessel Unitary, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IntegralEqOfQuotientMeasuresBesselUnitary.lean

import Mathlib
import Definitions.hex_7b.hex_88.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NCoords
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_48.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CutoffComputesBesselQuotientIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.SnMass
open scoped InnerProductSpace ENNReal
namespace GlobalTheory.SnMass.QuotUniq
end GlobalTheory.SnMass.QuotUniq


