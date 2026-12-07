-- Prove2me | Definitions.hex_f5.hex_e8.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_LagrangianUniqueness_LagAlg
-- name    : Development_WeilBound_ThetaLifts_LeviDeterminants_LagrangianUniqueness_LagAlg
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T07:58:26.773892+00:00
-- url     : https://prove2.me/theorems/f5e82c05-51a5-5c7c-a244-de1e50d980d5
-- title:
--   Lag Alg
-- statement:
--   Definitions and structural lemmas for Lag Alg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/LagrangianUniqueness/LagAlg.lean

import Definitions.hex_96.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_RationalUnitsHaarCharacterOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.WeilM GlobalTheory.CompanionTheory.ThetaAvg
open scoped Classical
noncomputable section
namespace PositivityTheory.ThKF0.LagAlg
variable {F : Type} [Field F] {κ : Type} [Fintype κ]
end PositivityTheory.ThKF0.LagAlg


