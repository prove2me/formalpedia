-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HtKernel.locHeight_infAt_le_height
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T02:24:02.108552+00:00
-- url     : https://prove2.me/submissions/da7acaa5-205a-46e7-9209-98fff0f95a0c

import Mathlib
import Definitions.hex_51.hex_8d.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_SelmerRankBounds_SelmerRankBoundLaurent
import Definitions.hex_5b.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemIntegralGLOfLocHeightLt
import Theorems.hex_a5.hex_75.Thm_GroundTheory_Automorphic_AutomorphicForm_locHeight_pos
import Theorems.hex_53.hex_fd.Thm_GroundTheory_Automorphic_AutomorphicForm_one_le_finprod_locHeight
import Theorems.hex_8c.hex_4e.Thm_GroundTheory_Automorphic_AutomorphicForm_one_le_locHeight
import Theorems.hex_6b.hex_7f.Thm_GroundTheory_Automorphic_AutomorphicForm_one_le_prod_locHeight
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain Topology
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Geo
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HtKernel
open AutomorphicForm
variable (K : Type) [Field K] [NumberField K] (n : ℕ)
attribute [local instance] properSpace_adic
namespace GlobalTheory.CompanionTheory.HtKernel
theorem _root_.solution (g : AdelicGLn.AdelicGL K n) (w : InfinitePlace K) :
    locHeight (infAt w g) ≤ AutomorphicForm.height g := by
  classical
  have h1 : locHeight (infAt w g) ≤ locHeight (infAt w g) ^ w.mult :=
    le_self_pow₀ (one_le_locHeight _) (InfinitePlace.mult_pos).ne'
  have h2 : locHeight (infAt w g) ^ w.mult ≤ ∏ w : InfinitePlace K, locHeight (infAt w g) ^ w.mult :=
by
    rw [← Finset.mul_prod_erase Finset.univ (fun w : InfinitePlace K => locHeight (infAt w g) ^ w.mult) (Finset.mem_univ w)]
    refine le_mul_of_one_le_right (pow_nonneg (locHeight_pos _).le _) ?_
    exact Finset.prod_induction _ (fun x : ℝ => 1 ≤ x) (fun _ _ hx hy => one_le_mul_of_one_le_of_one_le hx hy)
      le_rfl fun _ _ => one_le_pow₀ (one_le_locHeight _)
  exact (h1.trans h2).trans (le_mul_of_one_le_right (zero_le_one.trans (one_le_prod_locHeight g)) (one_le_finprod_locHeight g))
end GlobalTheory.CompanionTheory.HtKernel
