-- Prove2me | Definitions.hex_eb.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AmplitudeSchurBoundUniformConstants
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AmplitudeSchurBoundUniformConstants
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T03:59:44.690765+00:00
-- url     : https://prove2.me/theorems/ebc89d62-56fc-5b23-80b6-eb672ebdf425
-- title:
--   Amplitude Schur Bound Uniform Constants
-- statement:
--   Definitions and structural lemmas for Amplitude Schur Bound Uniform Constants, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/AmplitudeSchurBoundUniformConstants.lean

import Mathlib
import Definitions.hex_97.hex_af.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DegVand
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_fa.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableBcWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
noncomputable section
namespace GlobalTheory.Amp
open SchurBound
end GlobalTheory.Amp


