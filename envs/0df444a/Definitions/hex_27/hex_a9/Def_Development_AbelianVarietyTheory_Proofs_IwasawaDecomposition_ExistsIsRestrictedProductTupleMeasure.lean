-- Prove2me | Definitions.hex_27.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsRestrictedProductTupleMeasure
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsRestrictedProductTupleMeasure
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T00:01:40.733044+00:00
-- url     : https://prove2.me/theorems/27a960d3-5e2d-5828-a852-c48677736429
-- title:
--   Exists Is Restricted Product Tuple Measure
-- statement:
--   Definitions and structural lemmas for Exists Is Restricted Product Tuple Measure, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIsRestrictedProductTupleMeasure.lean

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_fd.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRestrictedProductMeasureCountableStatement
import Definitions.hex_8d.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurableEmbeddingAdelicTupleLocalComponentsStatement
import Definitions.hex_18.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralPointsFinitePlaceTensorPropertiesStatement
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
namespace GlobalTheory.GaugeEx
end GlobalTheory.GaugeEx


