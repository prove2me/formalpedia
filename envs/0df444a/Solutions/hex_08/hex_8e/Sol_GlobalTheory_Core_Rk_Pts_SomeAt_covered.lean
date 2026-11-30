-- Prove2me | solution 1 for GlobalTheory.Core.Rk.Pts.SomeAt.covered
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:22:38.060693+00:00
-- url     : https://prove2.me/submissions/715887d5-081e-4338-8bda-810253dc53c6

import Mathlib
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FiniteDimensionalMram
import Definitions.hex_4c.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealisedChainTorusEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk
open Formalism.BasicNotions
open GlobalTheory.Core.Rk.Pts
variable (F : Pts)
variable {F}
namespace GlobalTheory.Core.Rk.Pts
namespace SomeAt
theorem _root_.solution {Q : ℝ → ∀ D : D7, D.what₂.Word → Prop} (h : F.SomeAt Q) : F.Covered := by
  obtain ⟨x₀, h⟩ := h
  refine ⟨x₀, fun x hx i₀ u₀ hu => ?_⟩
  obtain ⟨i, h1, h2, -⟩ := h x hx i₀ u₀ hu
  exact ⟨i, h1, h2⟩
end SomeAt
end GlobalTheory.Core.Rk.Pts
