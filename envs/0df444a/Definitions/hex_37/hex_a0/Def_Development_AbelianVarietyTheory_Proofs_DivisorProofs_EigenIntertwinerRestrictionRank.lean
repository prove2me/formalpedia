-- Prove2me | Definitions.hex_37.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerRestrictionRank
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerRestrictionRank
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-10T14:24:44.340593+00:00
-- url     : https://prove2.me/theorems/37a0e1cd-c4df-59c6-96f3-41d23065fa68
-- title:
--   Eigen Intertwiner Restriction Rank
-- statement:
--   Definitions and structural lemmas for Eigen Intertwiner Restriction Rank, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenIntertwinerRestrictionRank.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_a9.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvaluationMapAdaptedPlaneEquivariantStatement
import Definitions.hex_aa.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvaluationMapAdaptedPlaneInjectiveStatement
import Definitions.hex_74.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvaluationMapAdaptedPlaneSurjectiveStatement
import Definitions.hex_60.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvaluationMapAdaptedPlaneContinuousStatement
import Definitions.hex_27.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveHomogeneousFunctionalLinearStatement
import Definitions.hex_dc.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvaluationMapAdaptedPlaneIntertwinesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
namespace GlobalTheory.ThKExpand
end GlobalTheory.ThKExpand


