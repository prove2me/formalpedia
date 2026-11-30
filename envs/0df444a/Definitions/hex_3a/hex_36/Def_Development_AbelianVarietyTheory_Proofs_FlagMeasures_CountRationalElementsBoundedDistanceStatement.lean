-- Prove2me | Definitions.hex_3a.hex_36.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CountRationalElementsBoundedDistanceStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_CountRationalElementsBoundedDistanceStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T13:29:35.089775+00:00
-- url     : https://prove2.me/theorems/3a36ff32-83b1-5c54-9365-14ca407c66e0
-- title:
--   Count Rational Elements Bounded Distance Statement
-- statement:
--   Definitions and structural lemmas for Count Rational Elements Bounded Distance Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CountRationalElementsBoundedDistanceStatement.lean

import Mathlib
import Definitions.hex_b4.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CountRationalElementsBoundedDistance
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ComplexOrder ContDiff


