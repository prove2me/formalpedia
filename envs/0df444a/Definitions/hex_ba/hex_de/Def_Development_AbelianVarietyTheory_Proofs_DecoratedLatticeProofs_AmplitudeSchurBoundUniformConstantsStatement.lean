-- Prove2me | Definitions.hex_ba.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AmplitudeSchurBoundUniformConstantsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AmplitudeSchurBoundUniformConstantsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T04:09:40.553422+00:00
-- url     : https://prove2.me/theorems/bade6da1-98cb-5f1e-b4f7-7874b1ea2cca
-- title:
--   Amplitude Schur Bound Uniform Constants Statement
-- statement:
--   Definitions and structural lemmas for Amplitude Schur Bound Uniform Constants Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/AmplitudeSchurBoundUniformConstantsStatement.lean

import Mathlib
import Definitions.hex_eb.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AmplitudeSchurBoundUniformConstants
import Definitions.hex_97.hex_af.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DegVand
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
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


