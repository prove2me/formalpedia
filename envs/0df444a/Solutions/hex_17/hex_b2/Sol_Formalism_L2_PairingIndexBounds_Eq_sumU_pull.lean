-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Eq.sumU_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:31:31.533521+00:00
-- url     : https://prove2.me/submissions/3e35b2e5-1bed-409c-acec-ad0cd0f782fd

import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_c3.hex_71.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_SemiCharImg
import Theorems.hex_c5.hex_52.Thm_Formalism_L2_Th1_H_pullOpU


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq
open Formalism.L2.Th1.H
variable {V : Type} [AddCommGroup V] [Module ℂ V] (H : Sesq V) (α : V → ℂ) (δ : V ≃ₗ[ℂ] V)
namespace Formalism.L2.PairingIndexBounds.Eq
theorem _root_.solution (hI : IsIsom H H (δ : V →ₗ[ℂ] V)) (hα : ∀ x, α (δ x) = α x) (S : Finset V) (F : V → ℂ) (z : V) :
    pullInv δ (sumU H α S F) z = sumU H α (S.image δ) (pullInv δ F) z := by
  unfold sumU
  rw [Finset.sum_image (fun x _ y _ h => δ.injective h)]
  show ∑ x ∈ S, α x * opU H x F (δ.symm z) = _
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hα, ← pullOpU V H δ hI x F z]
  rfl
end Formalism.L2.PairingIndexBounds.Eq
