-- Prove2me | Definitions.hex_03.hex_45.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TvApproxTendstoL2Cutoff
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_TvApproxTendstoL2Cutoff
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-05T23:11:49.613693+00:00
-- url     : https://prove2.me/theorems/034512c7-cc52-5ae0-8aa1-cd0cc737447b
-- title:
--   Tv Approx Tendsto L2 Cutoff
-- statement:
--   Definitions and structural lemmas for Tv Approx Tendsto L2 Cutoff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/TvApproxTendstoL2Cutoff.lean

import Mathlib
import Definitions.hex_8e.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_Jets_ImportsAlt
import Definitions.hex_e5.hex_cb.Def_Formalism_HermitianCurvature_HerGenC
import Definitions.hex_d4.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutDec
import Definitions.hex_76.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopFirstOfParts
import Definitions.hex_9d.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MemLpTwoAndTendstoOfCauchyOfAeTendsto
import Definitions.hex_25.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevelZeroPairingCompactApproximantsCauchyBoundStatement
import Definitions.hex_eb.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevelZeroFormEqBigCellIntegralTopDensityCompactStatement
import Definitions.hex_30.hex_54.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TopVectorAddSmulCompactCoefficientsStatement
import Definitions.hex_dc.hex_66.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TendstoTopVectorCompactApproximantsBigCellStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.TopVec Filter Topology MeasureTheory
namespace GlobalTheory.TopVec
end GlobalTheory.TopVec


