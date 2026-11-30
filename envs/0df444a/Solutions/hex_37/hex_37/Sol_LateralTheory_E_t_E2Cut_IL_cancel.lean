-- Prove2me | solution 1 for LateralTheory.E.t_E2Cut.IL.cancel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:55:42.534568+00:00
-- url     : https://prove2.me/submissions/25a729c6-160e-428f-a3da-17be8ba3b09a

import Definitions.hex_f7.hex_ab.Def_Development_EtaleCohomology_EtaleSheaves_EtaleChapterETwo
import Definitions.hex_92.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_LineHigh
import Theorems.hex_a2.hex_e2.Thm_LateralTheory_E_t_E2Cut_IsLine_bc
import Theorems.hex_95.hex_8a.Thm_LateralTheory_E_t_E2Cut_IL_bc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.t_E2Cut
namespace LateralTheory.E.t_E2Cut
namespace IL
theorem _root_.solution {W T S : Scheme.{0}} {c : W ⟶ T} {k : T ⟶ S} (hk : IsIntegralHom k) (h : IL (c ≫ k)) : IL c := by
  obtain ⟨L, u, l, hu, hl, e⟩ := h
  refine ⟨pullback l k, pullback.lift u c e, pullback.snd l k, ?_, hl.bc (IsPullback.of_hasPullback l k), pullback.lift_snd _ _ _⟩
  have : IsIntegralHom (pullback.lift u c e ≫ pullback.fst l k) := by rwa [pullback.lift_fst]
  exact IsIntegralHom.of_comp _ (pullback.fst l k)
end IL
end LateralTheory.E.t_E2Cut
