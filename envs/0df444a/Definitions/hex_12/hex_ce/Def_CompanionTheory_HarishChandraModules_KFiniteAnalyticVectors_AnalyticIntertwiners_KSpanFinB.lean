-- Prove2me | Definitions.hex_12.hex_ce.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_KSpanFinB
-- name    : CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_KSpanFinB
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-30T16:41:50.239303+00:00
-- url     : https://prove2.me/theorems/12cee58b-5a4c-5d0f-b7e6-59c552c27b92
-- title:
--   KSpan Fin B
-- statement:
--   Definitions and structural lemmas for KSpan Fin B, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/KSpanFinB.lean

import Definitions.hex_cc.hex_bd.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_SecondDerivativeHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped InnerProductSpace
noncomputable section
namespace CompanionTheory.D.gk.HC
open ReciprocityTheory.ChartRestriction.DS
section
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
end
end CompanionTheory.D.gk.HC


