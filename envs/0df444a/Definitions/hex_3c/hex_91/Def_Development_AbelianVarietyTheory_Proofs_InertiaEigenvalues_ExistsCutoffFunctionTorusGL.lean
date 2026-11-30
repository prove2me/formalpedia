-- Prove2me | Definitions.hex_3c.hex_91.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCutoffFunctionTorusGL
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCutoffFunctionTorusGL
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T00:05:52.840756+00:00
-- url     : https://prove2.me/theorems/3c91241e-0c48-5a84-8c1e-422839311892
-- title:
--   Exists Cutoff Function Torus GL
-- statement:
--   Definitions and structural lemmas for Exists Cutoff Function Torus GL, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCutoffFunctionTorusGL.lean

import Mathlib
import Definitions.hex_8b.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LeftMulTau
import Definitions.hex_38.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLocallyConstantCutoffClosedEmbeddingStatement
import Definitions.hex_50.hex_84.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjugatesSeparableMatrixCompactModCentralizerStatement
import Definitions.hex_6b.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaleUnitsHaarMeasureDivAbsIsHaarMeasureStatement
import Definitions.hex_ce.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsClosedEmbeddingLeftMulMatrixPowerBasisUnitsHomStatement
import Definitions.hex_75.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUnitLeftMulMatrixOfCommuteCompanionStatement
import Definitions.hex_78.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharpolyCompanionMatrixEtaleGeneratorSeparableStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.JR Matrix MeasureTheory Filter Topology
namespace GlobalTheory.JR.LinDesc
end GlobalTheory.JR.LinDesc


