-- Prove2me | Definitions.hex_93.hex_b2.Def_Development_WeilBound_ThetaLifts_LatticeBasics_BoxFinA
-- name    : Development_WeilBound_ThetaLifts_LatticeBasics_BoxFinA
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T21:35:08.748627+00:00
-- url     : https://prove2.me/theorems/93b2b962-7393-5520-9a48-a063b220982e
-- title:
--   Box Fin A
-- statement:
--   Definitions and structural lemmas for Box Fin A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/BoxFinA.lean

import Mathlib
import Definitions.hex_95.hex_83.Def_Development_WeilBound_ThetaLifts_LatticeBasics_RealInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ThK.Dbl.Box
open scoped SchwartzMap
open GlobalTheory.ThK.Dbl.Dense Complex
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
structure Gau (f : 𝓢(V, ℂ)) (m : V →ₗ[ℝ] V →ₗ[ℝ] ℂ) : Prop where
  ne : ∀ y, f y ≠ 0
  der : ∀ a y, fderiv ℝ f y a = m a y * f y
  symm : ∀ a y, m a y = m y a
  neg : ∀ a, a ≠ 0 → (m a a).re < 0
end GlobalTheory.ThK.Dbl.Box
end


