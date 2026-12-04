-- Prove2me | Definitions.hex_31.hex_61.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_LeSuccIff
-- name    : Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_LeSuccIff
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T21:37:03.872153+00:00
-- url     : https://prove2.me/theorems/3161c639-88e2-5c3d-8a8f-f8e7bd509a82
-- title:
--   Le Succ Iff
-- statement:
--   Definitions and structural lemmas for Le Succ Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/LeSuccIff.lean

import Definitions.hex_cd.hex_7a.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_KeyThree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
namespace PositivityTheory.ThKEnd.Cusp.LocB
open ValuativeRel GlobalTheory.WeilM GlobalTheory.SplitFlip
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n d : ℕ} {ϖ : kˣ}
def Le (ϖ : kˣ) (e : ℤ) (x : k) : Prop := valuation k x ≤ valuation k (ϖ : k) ^ e
def Box (ϖ : kˣ) (e : Fin n → Fin d → ℤ) : Set (Matrix (Fin n) (Fin d) k) := {Y | ∀ x y, Le ϖ (e x y) (Y x y)}
def Piv (ϖ : kˣ) (a : Fin n) (i : Fin d) (e : Fin n → Fin d → ℤ) : Set (Matrix (Fin n) (Fin d) k) :=
  {Y | Y ∈ Box ϖ e ∧ valuation k (Y a i) = valuation k (ϖ : k) ^ e a i}
end PositivityTheory.ThKEnd.Cusp.LocB
end


