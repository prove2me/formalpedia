-- Prove2me | Definitions.hex_0c.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFrameModelEvaluation
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFrameModelEvaluation
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T21:30:39.902479+00:00
-- url     : https://prove2.me/theorems/0cf638b6-e447-5843-911f-72aa38d3984b
-- title:
--   Unitary Frame Model Evaluation
-- statement:
--   Definitions and structural lemmas for Unitary Frame Model Evaluation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryFrameModelEvaluation.lean

import Mathlib
import Definitions.hex_cf.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajINonneg
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_e4.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryTorusElementExistsStatement
import Definitions.hex_c7.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameTorusLatticeActionStatement
import Definitions.hex_38.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairFunctionalNonvanishingStatement
import Definitions.hex_b8.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryInverseInfiniteNonzeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThKSoDecay GlobalTheory.ThKTorus
namespace GlobalTheory.ThKTorus
end GlobalTheory.ThKTorus


