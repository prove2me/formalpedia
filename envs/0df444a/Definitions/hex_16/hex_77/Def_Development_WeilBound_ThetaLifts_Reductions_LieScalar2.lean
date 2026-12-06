-- Prove2me | Definitions.hex_16.hex_77.Def_Development_WeilBound_ThetaLifts_Reductions_LieScalar2
-- name    : Development_WeilBound_ThetaLifts_Reductions_LieScalar2
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T03:20:10.285205+00:00
-- url     : https://prove2.me/theorems/1677613b-7714-52b9-a752-e24ec1002f73
-- title:
--   Lie Scalar2
-- statement:
--   Definitions and structural lemmas for Lie Scalar2, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/LieScalar2.lean

import Mathlib
import Definitions.hex_73.hex_61.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_TraceBlocks
import Definitions.hex_d6.hex_00.Def_Development_WeilBound_ThetaLifts_Reductions_SymplOfMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Classical Real SchwartzMap
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift Complex
namespace PositivityTheory.ThKR
open PositivityTheory.RL PositivityTheory.RL.Up
end PositivityTheory.ThKR
end


