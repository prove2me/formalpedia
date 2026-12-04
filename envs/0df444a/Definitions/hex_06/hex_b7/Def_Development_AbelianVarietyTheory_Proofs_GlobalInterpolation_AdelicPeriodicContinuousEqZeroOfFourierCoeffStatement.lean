-- Prove2me | Definitions.hex_06.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdelicPeriodicContinuousEqZeroOfFourierCoeffStatement
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdelicPeriodicContinuousEqZeroOfFourierCoeffStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T19:23:21.965721+00:00
-- url     : https://prove2.me/theorems/06b7caaa-096d-5204-9698-5f93ed9031e4
-- title:
--   Adelic Periodic Continuous Eq Zero Of Fourier Coeff Statement
-- statement:
--   Definitions and structural lemmas for Adelic Periodic Continuous Eq Zero Of Fourier Coeff Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/AdelicPeriodicContinuousEqZeroOfFourierCoeffStatement.lean

import Mathlib
import Definitions.hex_22.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdelicPeriodicContinuousEqZeroOfFourierCoeff
import Definitions.hex_9a.hex_98.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DecayZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx GlobalTheory.SWQ
open scoped TensorProduct NNReal ENNReal


