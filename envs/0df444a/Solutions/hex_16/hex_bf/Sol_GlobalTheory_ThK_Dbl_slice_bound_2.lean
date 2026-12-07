-- Prove2me | solution 2 for GlobalTheory.ThK.Dbl.slice_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:07:25.31083+00:00
-- url     : https://prove2.me/submissions/dc83bd8a-f0fb-4a09-8b2a-a4cd476d1d3d

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_42.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpace
import Definitions.hex_f8.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixAdelic
import Definitions.hex_d9.hex_7b.Def_Development_WeilBound_ThetaLifts_LatticeBasics_SliceSeminorm
import Theorems.hex_8b.hex_17.Thm_GlobalTheory_ThK_Dbl_slice_seminorm
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix SchwartzMap Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {κ : Type} [Fintype κ]
namespace GlobalTheory.ThK.Dbl
theorem _root_.solution (T : 𝓢(κ → V, ℂ) →L[ℂ] 𝓢(κ → V, ℂ)) (f : 𝓢(κ ⊕ κ → V, ℂ)) (N k : ℕ) :
    ∃ C : ℝ, ∀ x y, ‖x‖ ^ N * (‖y‖ ^ k * ‖T (slice x f) y‖) ≤ C := by
  obtain ⟨s, C, -, h⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ (κ → V) ℂ)
    ((schwartzSeminormFamily ℂ (κ → V) ℂ (k, 0)).comp T.toLinearMap)
    (((schwartz_withSeminorms ℂ (κ → V) ℂ).continuous_seminorm (k, 0)).comp T.continuous)
  refine ⟨C * ∑ i ∈ s, 2 ^ N * SchwartzMap.seminorm ℂ (N + i.1) i.2 f, fun x y => ?_⟩
  have h1 : ‖y‖ ^ k * ‖T (slice x f) y‖ ≤ C * ∑ i ∈ s, SchwartzMap.seminorm ℂ i.1 i.2 (slice x f) := by
    refine (SchwartzMap.norm_pow_mul_le_seminorm ℂ _ k y).trans ((h (slice x f)).trans ?_)
    refine mul_le_mul_of_nonneg_left (Seminorm.finset_sup_apply_le (by positivity) fun i hi => ?_) C.2
    exact Finset.single_le_sum (f := fun i : ℕ × ℕ => SchwartzMap.seminorm ℂ i.1 i.2 (slice x f))
      (fun _ _ => apply_nonneg _ _) hi
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
  rw [mul_left_comm, Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => slice_seminorm f N _ _ x) C.2
end GlobalTheory.ThK.Dbl
