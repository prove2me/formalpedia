-- Prove2me | Definitions.hex_b0.hex_c5.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_PSmoNorm
-- name    : Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_PSmoNorm
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-07T22:20:09.27581+00:00
-- url     : https://prove2.me/theorems/b0c5390a-8c90-5224-b918-e2c25be2cf23
-- title:
--   PSmo Norm
-- statement:
--   Definitions and structural lemmas for PSmo Norm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/PSmoNorm.lean

import Definitions.hex_67.hex_f9.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_WhittakerVanishingImpliesZero
import Definitions.hex_12.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFiniteMeasureQuotMeasure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter BoundedContinuousFunction
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.LFun Formalism.UG Formalism.L2.Host
namespace PositivityTheory.jumpWindows
end PositivityTheory.jumpWindows
end


