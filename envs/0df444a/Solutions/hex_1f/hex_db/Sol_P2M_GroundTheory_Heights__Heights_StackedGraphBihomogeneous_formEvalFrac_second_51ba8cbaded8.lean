-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_StackedGraphBihomogeneous_formEvalFrac_second_51ba8cbaded8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:54:39.485698+00:00
-- url     : https://prove2.me/submissions/4996cfd8-20fe-438f-8bd3-4172f3f7a33f

import Mathlib
import Definitions.hex_73.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcLead
import Definitions.hex_77.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedGraphBihomog
import Theorems.hex_88.hex_27.Thm_P2M_GroundTheory_Heights__Heights_DualStackedExcLeadExample_stackedFormEval_second_0874477a6bad


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.StackedGraphBihomogeneous
variable {K : Type} [Field K] [NumberField K] {i : ℕ} {F F' : HermLattice K i} {T : Type}
namespace GroundTheory.Heights₂.Heights.StackedGraphBihomogeneous
theorem _root_.solution (b : Module.Basis T ℤ (dualLattice F)) (b' : Module.Basis T ℤ (dualLattice F'))
    {a : T → ℤ} (hb : ∀ t, (b t : Fin i → K) = a t • (b' t : Fin i → K)) (t : T) :
    formEvalFrac b b' (X ⟨Sum.inr (), t⟩) = (a t : ProjField K i) * dualLatticeCoord b' ⟨(), t⟩ := by
  have h : (X ⟨Sum.inr (), t⟩ : MRing (stackedBlocks T)) = graphSecond t := rfl
  rw [formEvalFrac, RingHom.comp_apply, h, DualStackedExcLeadExample.stackedFormEval_second, hb t,
    dualLatticeCoord, ← map_intCast (algebraMap (MvPolynomial (Fin i) K) (ProjField K i)), ← map_mul]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Pi.smul_apply, zsmul_eq_mul, map_mul, ← mul_assoc, map_intCast]
end GroundTheory.Heights₂.Heights.StackedGraphBihomogeneous
