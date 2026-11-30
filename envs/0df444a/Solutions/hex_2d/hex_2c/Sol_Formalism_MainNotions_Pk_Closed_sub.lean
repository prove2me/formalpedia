-- Prove2me | solution 1 for Formalism.MainNotions.Pk.Closed.sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:05:30.604632+00:00
-- url     : https://prove2.me/submissions/faa92a4e-72ad-4edf-8aa3-ab416d9c640d

import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_26.hex_05.Def_Formalism_SharpRestriction_SmoothDesignExistence_DGamSmooth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pk
open Formalism.BasicNotions
namespace Formalism.MainNotions.Pk
namespace Closed
theorem _root_.solution {𝒞 𝒞' : FamClass} {P : ∀ {eps : ℝ}, FamP eps → ℝ → Prop} (h : Closed 𝒞 P)
    (hs : ∀ {eps : ℝ} (Fm : FamP eps), 𝒞' Fm → 𝒞 Fm) : Closed 𝒞' P := by
  obtain ⟨e1, he1, h1⟩ := h
  refine ⟨e1, he1, fun eps h0 hle => ?_⟩
  obtain ⟨K, hK⟩ := h1 eps h0 hle
  exact ⟨K, fun Fm CH hc hL => hK Fm CH (hs Fm hc) hL⟩
end Closed
end Formalism.MainNotions.Pk
