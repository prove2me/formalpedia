-- Prove2me | Definitions.hex_c6.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramMapPairsContinuousDensityNearDiagonalStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramMapPairsContinuousDensityNearDiagonalStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-02T12:27:44.39718+00:00
-- url     : https://prove2.me/theorems/c61b718c-a117-5eca-b9a2-b8bcd072f852
-- title:
--   Gram Map Pairs Continuous Density Near Diagonal Statement
-- statement:
--   Definitions and structural lemmas for Gram Map Pairs Continuous Density Near Diagonal Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GramMapPairsContinuousDensityNearDiagonalStatement.lean

import Mathlib
import Definitions.hex_4a.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramMapPairsContinuousDensityNearDiagonal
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


