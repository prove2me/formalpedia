-- Prove2me | Definitions.hex_c3.hex_37.Def_Development_WeilBound_ThetaLifts_SchwartzMoments_EqZeroOfMoments
-- name    : Development_WeilBound_ThetaLifts_SchwartzMoments_EqZeroOfMoments
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T11:17:56.176051+00:00
-- url     : https://prove2.me/theorems/c3378fdd-e234-505d-bb0e-4188fbc50162
-- title:
--   Eq Zero Of Moments
-- statement:
--   Definitions and structural lemmas for Eq Zero Of Moments, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SchwartzMoments/EqZeroOfMoments.lean

import Mathlib
import Definitions.hex_8f.hex_c2.Def_Development_WeilBound_ThetaLifts_SchwartzMoments_MulLPowApply
import Definitions.hex_7f.hex_57.Def_Development_WeilBound_ThetaLifts_SchwartzMoments_JetApply
import Definitions.hex_10.hex_db.Def_Development_WeilBound_ThetaLifts_SchwartzMoments_DenseC
import Definitions.hex_c4.hex_23.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_DictIrr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.ThKOwn
open Filter Topology Complex PositivityTheory.ThKG.Loc.Bump
open scoped SchwartzMap ContDiff
def polE {n : ℕ} (P : MvPolynomial (Fin n) ℂ) (y : EuclideanSpace ℝ (Fin n)) : ℂ :=
  MvPolynomial.eval (fun i => ((y i : ℝ) : ℂ)) P
end PositivityTheory.ThKOwn
end


