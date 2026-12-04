-- Prove2me | Definitions.hex_91.hex_64.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_ColOpSingle
-- name    : Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_ColOpSingle
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T23:34:41.781172+00:00
-- url     : https://prove2.me/theorems/91649e5b-2abc-5e59-922f-f8deff1d0b8f
-- title:
--   Col Op Single
-- statement:
--   Definitions and structural lemmas for Col Op Single, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/ColOpSingle.lean

import Definitions.hex_31.hex_61.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_LeSuccIff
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
  {ξ : kˣ →* ℂˣ} {ψ : AddChar k ℂ} {c : ℤ} {l : (Matrix (Fin n) (Fin d) k → ℂ) →ₗ[ℂ] ℂ} {i₀ i₁ : Fin d}
def ex (a : Fin n) (i : Fin d) (p : ℤ) (T : Finset (Fin n)) (β γ : Fin d → ℤ) : Fin n → Fin d → ℤ :=
  fun x y => if y = i then (if x = a ∨ x ∈ T then p else p + 1) else if x = a then β y else γ y
def val (ϖ : kˣ) (l : (Matrix (Fin n) (Fin d) k → ℂ) →ₗ[ℂ] ℂ) (a : Fin n) (i : Fin d) (p : ℤ) (T : Finset (Fin n))
    (β γ : Fin d → ℤ) : ℂ := l ((Piv ϖ a i (ex a i p T β γ)).indicator 1)
def bs (i₁ : Fin d) (μ : ℤ) : Fin d → ℤ := fun y => if y = i₁ then μ else 0
def bx (ϖ : kˣ) (l : (Matrix (Fin n) (Fin d) k → ℂ) →ₗ[ℂ] ℂ) (i₀ i₁ : Fin d) (T : Finset (Fin n)) (p μ : ℤ) : ℂ :=
  l ((Box ϖ fun x y => if y = i₀ then (if x ∈ T then p else p + 1) else bs i₁ μ y).indicator 1)
end LocB
end PositivityTheory.ThKEnd.Cusp
end


