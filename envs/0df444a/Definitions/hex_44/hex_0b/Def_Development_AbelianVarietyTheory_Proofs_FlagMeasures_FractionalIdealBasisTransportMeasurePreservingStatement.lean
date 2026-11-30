-- Prove2me | Definitions.hex_44.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FractionalIdealBasisTransportMeasurePreservingStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_FractionalIdealBasisTransportMeasurePreservingStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T13:56:48.508589+00:00
-- url     : https://prove2.me/theorems/440b7ae9-c68c-5846-b0c3-333a7cffdb08
-- title:
--   Fractional Ideal Basis Transport Measure Preserving Statement
-- statement:
--   Definitions and structural lemmas for Fractional Ideal Basis Transport Measure Preserving Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FractionalIdealBasisTransportMeasurePreservingStatement.lean

import Mathlib
import Definitions.hex_fa.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FractionalIdealBasisTransportMeasurePreserving
import Definitions.hex_21.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ImV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN GlobalTheory.SnMass.SkewVol
open scoped TensorProduct ENNReal nonZeroDivisors Classical


