-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LR.liftWeyl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:41:13.800773+00:00
-- url     : https://prove2.me/submissions/9d57bd09-4e3d-44c7-8a52-b17c593d469e

import Definitions.hex_2f.hex_d1.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_XiOfDepth2
import Definitions.hex_31.hex_f4.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LrjTransposeLift
import Theorems.hex_08.hex_75.Thm_Formalism_CohomologicalDescent_LR_lrc_intQ_apply
import Theorems.hex_91.hex_46.Thm_Formalism_CohomologicalDescent_LR_res_applyWord
import Theorems.hex_a7.hex_95.Thm_Formalism_CohomologicalDescent_LR_res_hw
import Theorems.hex_48.hex_23.Thm_Formalism_GradedWeylDivisibility_lclosedeq_applyWord_map
import Theorems.hex_f8.hex_a4.Thm_Formalism_GradedWeylDivisibility_lclosedeq_hw_map
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LR
open Formalism.GradedWeylDivisibility Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample
namespace Formalism.CohomologicalDescent.LR
theorem _root_.solution (p q w : ℕ) (lam2 : Fin q → ℕ) (ha : Antitone lam2) (hb : ∀ b, lam2 b ≤ w)
    (y : MvPolynomial (Fin q × Fin q) ℤ) (hy : y ∈ weyl ℤ q q le_rfl lam2) :
    ∃ d ∈ LevZ p q w lam2, res ℚ p q d = intQ q q y := by
  unfold weyl at hy
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨ω, rfl⟩ := hx
    refine ⟨applyWord ℚ (liftWord p ω) (hw ℚ le_rfl (LD.blockWt p q w lam2)), Submodule.subset_span ⟨ω, rfl⟩, ?_⟩
    rw [res_applyWord, res_hw p q w lam2 ha hb, lrc_intQ_apply, ← lclosedeq_applyWord_map, lclosedeq_hw_map]
  | zero => exact ⟨0, Submodule.zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨d1, h1, e1⟩ := hx
    obtain ⟨d2, h2, e2⟩ := hy
    exact ⟨d1 + d2, Submodule.add_mem _ h1 h2, by rw [map_add, map_add, e1, e2]⟩
  | smul c x _ hx =>
    obtain ⟨d1, h1, e1⟩ := hx
    exact ⟨c • d1, Submodule.smul_mem _ c h1, by rw [map_zsmul, map_zsmul, e1]⟩
end Formalism.CohomologicalDescent.LR
