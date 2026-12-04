-- Prove2me | Definitions.hex_35.hex_ec.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_DqStmt
-- name    : Development_WeilBound_ThetaLifts_LeviDeterminants_DqStmt
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T23:12:48.710764+00:00
-- url     : https://prove2.me/theorems/35ecda25-1d38-55a8-a7c8-d3136af2a07c
-- title:
--   Dq Stmt
-- statement:
--   Definitions and structural lemmas for Dq Stmt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/DqStmt.lean

import Definitions.hex_1e.hex_be.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_NormIteratedFDerivIdLeOneAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace PositivityTheory.ThKF0
def SchwartzDq : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (a : V) (L : V →L[ℝ] ℝ) (f : SchwartzMap V ℂ)
    (G : ℝ → SchwartzMap V ℂ), (∀ t x, G t x = Lib.hl a L t f x) → ∀ T : SchwartzMap V ℂ →L[ℂ] ℂ,
      HasDerivAt (fun t => T (G t)) (T (Lib.dop a L f)) 0
end PositivityTheory.ThKF0


