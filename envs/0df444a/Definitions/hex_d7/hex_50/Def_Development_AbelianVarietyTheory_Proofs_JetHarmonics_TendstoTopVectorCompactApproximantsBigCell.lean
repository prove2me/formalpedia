-- Prove2me | Definitions.hex_d7.hex_50.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TendstoTopVectorCompactApproximantsBigCell
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_TendstoTopVectorCompactApproximantsBigCell
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T23:58:20.602878+00:00
-- url     : https://prove2.me/theorems/d7505519-31d7-59b5-9620-fae3c00ef712
-- title:
--   Tendsto Top Vector Compact Approximants Big Cell
-- statement:
--   Definitions and structural lemmas for Tendsto Top Vector Compact Approximants Big Cell, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/TendstoTopVectorCompactApproximantsBigCell.lean

import Mathlib
import Definitions.hex_8e.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_Jets_ImportsAlt
import Definitions.hex_e5.hex_cb.Def_Formalism_HermitianCurvature_HerGenC
import Definitions.hex_82.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyContinuousOn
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
open Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBE
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
end GlobalTheory.TopVec


