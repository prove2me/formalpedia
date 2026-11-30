-- Prove2me | Definitions.hex_66.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilFormulaHaarOrbitStabilizer
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilFormulaHaarOrbitStabilizer
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T23:23:07.925344+00:00
-- url     : https://prove2.me/theorems/6612ff83-c8b0-568e-8d6f-067fb70d1828
-- title:
--   Weil Formula Haar Orbit Stabilizer
-- statement:
--   Definitions and structural lemmas for Weil Formula Haar Orbit Stabilizer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WeilFormulaHaarOrbitStabilizer.lean

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_89.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurableSetOrbitExistsMeasurableSection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal Pointwise
namespace GlobalTheory.GaugeWeil
end GlobalTheory.GaugeWeil


