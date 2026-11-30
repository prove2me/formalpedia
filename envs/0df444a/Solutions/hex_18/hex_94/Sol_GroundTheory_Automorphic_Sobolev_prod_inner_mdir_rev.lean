-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.prod_inner_mdir_rev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:42:40.18208+00:00
-- url     : https://prove2.me/submissions/30e2a046-872a-4506-99ec-b71c73a24f02

import Mathlib
import Definitions.hex_bf.hex_dd.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticSmooth
import Definitions.hex_82.hex_e9.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticDiffOp
import Theorems.hex_be.hex_f8.Thm_GroundTheory_Automorphic_Sobolev_prod_inner_mdir

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open TemperedDistribution MeasureTheory FourierTransform LineDeriv
open scoped SchwartzMap ENNReal ContDiff
noncomputable section
set_option linter.unusedSectionVars false
variable {n : ℕ}
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution (α : Fin n → ℕ) (ξ : EuclideanSpace ℝ (Fin n)) :
    ∏ j, inner ℝ ξ ((mdir α ∘ Fin.rev) j) = mpow α ξ := by
  rw [← prod_inner_mdir]
  exact Fintype.prod_equiv Fin.revPerm _ _ fun j ↦ rfl
end GroundTheory.Automorphic.Sobolev
