-- Prove2me | Definitions.hex_50.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralEqOfQuotientMeasuresBesselUnitaryStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralEqOfQuotientMeasuresBesselUnitaryStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T13:12:44.862729+00:00
-- url     : https://prove2.me/theorems/504b2fbb-84e1-5a96-9a1e-5d92fe1178b7
-- title:
--   Integral Eq Of Quotient Measures Bessel Unitary Statement
-- statement:
--   Definitions and structural lemmas for Integral Eq Of Quotient Measures Bessel Unitary Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IntegralEqOfQuotientMeasuresBesselUnitaryStatement.lean

import Mathlib
import Definitions.hex_73.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralEqOfQuotientMeasuresBesselUnitary
import Definitions.hex_7b.hex_88.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NCoords
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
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


