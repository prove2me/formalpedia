-- Prove2me | Definitions.hex_8b.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeetOfSteps
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeetOfSteps
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T11:03:55.483319+00:00
-- url     : https://prove2.me/theorems/8bb87e3c-843b-53f3-8de2-7d8b34ed6eb0
-- title:
--   Meet Of Steps
-- statement:
--   Definitions and structural lemmas for Meet Of Steps, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeetOfSteps.lean

import Mathlib
import Definitions.hex_67.hex_f9.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_WhittakerVanishingImpliesZero
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_33.hex_37.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsMirabolicWhittakerStageOfIsCuspFormStatement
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
open PositivityTheory.jumpWindows
namespace GlobalTheory.CompanionTheory.ClosedInvariantMeet
end GlobalTheory.CompanionTheory.ClosedInvariantMeet
end


