-- Prove2me | Definitions.hex_65.hex_71.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_GramDetInequalitiesClosedForms
-- name    : Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_GramDetInequalitiesClosedForms
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T05:34:04.599618+00:00
-- url     : https://prove2.me/theorems/65717c3e-415f-4b2b-95c5-c5dca9f2cbfe
-- title:
--   Gram Det Inequalities Closed Forms
-- statement:
--   Definitions and structural lemmas for Gram Det Inequalities Closed Forms, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/GramDetInequalitiesClosedForms.lean

import Mathlib
import Definitions.hex_95.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsDetAddEqDetMulDetOneAdd
import Definitions.hex_bf.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_GramDetCauchySchwarzOfDetMono
import Definitions.hex_e5.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_GramDetFromColsEqZero
import Definitions.hex_b1.hex_17.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsScalarSubPosSemidef
import Definitions.hex_28.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_GramDetRePosIffInjective
import Definitions.hex_a7.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_UniformLogExpansionOfPointwise
import Definitions.hex_42.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsRpowNegSumLeOfSumLog
import Definitions.hex_5f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_GramDetContraction
import Definitions.hex_6f.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_OffDiagonalMatrixUnitsIrreducible
import Definitions.hex_1c.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsFiniteSymmetricIrreducibleRotations
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Matrix
open scoped ComplexOrder ENNReal Pointwise
namespace GlobalTheory
end GlobalTheory


