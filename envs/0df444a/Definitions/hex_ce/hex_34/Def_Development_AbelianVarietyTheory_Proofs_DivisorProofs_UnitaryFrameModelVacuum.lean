-- Prove2me | Definitions.hex_ce.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFrameModelVacuum
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFrameModelVacuum
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:23:28.863799+00:00
-- url     : https://prove2.me/theorems/ce34fead-aa9f-56a5-a7ed-7709d42d1144
-- title:
--   Unitary Frame Model Vacuum
-- statement:
--   Definitions and structural lemmas for Unitary Frame Model Vacuum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryFrameModelVacuum.lean

import Mathlib
import Definitions.hex_cf.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajINonneg
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_f5.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairFrameBlockEigenRelationStatement
import Definitions.hex_e6.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvaluationCompactSetBoundStatement
import Definitions.hex_95.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockScaledNormDecayStatement
import Definitions.hex_bc.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockScaledIntegralOfLocalStatement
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


