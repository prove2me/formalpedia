-- Prove2me | Definitions.hex_88.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FibreMeasureInvariantSupportedOrbitNeZeroStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FibreMeasureInvariantSupportedOrbitNeZeroStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T00:19:16.894068+00:00
-- url     : https://prove2.me/theorems/889261a0-9b2f-556e-b511-5d524f5944c8
-- title:
--   Fibre Measure Invariant Supported Orbit Ne Zero Statement
-- statement:
--   Definitions and structural lemmas for Fibre Measure Invariant Supported Orbit Ne Zero Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FibreMeasureInvariantSupportedOrbitNeZeroStatement.lean

import Mathlib
import Definitions.hex_0e.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FibreMeasureInvariantSupportedOrbitNeZero
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal


