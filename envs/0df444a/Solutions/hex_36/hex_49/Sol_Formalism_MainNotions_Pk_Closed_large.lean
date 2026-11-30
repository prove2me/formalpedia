-- Prove2me | solution 1 for Formalism.MainNotions.Pk.Closed.large
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:36:52.67683+00:00
-- url     : https://prove2.me/submissions/b6dcd46c-f485-4ca4-b91b-69a136c3d3b4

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
theorem _root_.solution {𝒞 : FamClass} {P Q : ∀ {eps : ℝ}, FamP eps → ℝ → Prop} (K0 : TransportedAlt) (hP : Closed 𝒞 P)
    (h : ∀ {eps : ℝ} (Fm : FamP eps) (CH : ℝ), Fm.Large K0 CH → P Fm CH → Q Fm CH) : Closed 𝒞 Q := by
  obtain ⟨e1, he1, h1⟩ := hP
  refine ⟨e1, he1, fun eps h0 hle => ?_⟩
  obtain ⟨K1, hK1⟩ := h1 eps h0 hle
  refine ⟨⟨max K0.pre K1.pre, fun l => max (K0.t l) (K1.t l), fun l => max (K0.mid l) (K1.mid l),
    fun l => max (K0.last l) (K1.last l)⟩, fun Fm CH hc hL => ?_⟩
  unfold FamP.Large at hL
  obtain ⟨hA, -, hC, hD⟩ := hL
  have hL0 : Fm.Large K0 CH := by
    unfold FamP.Large
    exact ⟨fun c hc' => le_trans (le_max_left _ _) (hA c hc'), trivial,
      fun c hc' => le_trans (le_max_left _ _) (hC c hc'), fun c hc' => le_trans (le_max_left _ _) (hD c hc')⟩
  have hL1 : Fm.Large K1 CH := by
    unfold FamP.Large
    exact ⟨fun c hc' => le_trans (le_max_right _ _) (hA c hc'), trivial,
      fun c hc' => le_trans (le_max_right _ _) (hC c hc'), fun c hc' => le_trans (le_max_right _ _) (hD c hc')⟩
  exact h Fm CH hL0 (hK1 Fm CH hc hL1)
end Closed
end Formalism.MainNotions.Pk
