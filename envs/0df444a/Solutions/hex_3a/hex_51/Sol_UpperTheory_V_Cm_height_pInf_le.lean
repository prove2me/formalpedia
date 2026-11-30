-- Prove2me | solution 1 for UpperTheory.V.Cm.height_pInf_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T22:04:49.69823+00:00
-- url     : https://prove2.me/submissions/ba0474d9-512b-47cb-b099-4a1c114701e1

import Definitions.hex_a9.hex_16.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ArchimedeanCompact_InfEmbGrpEq
import Definitions.hex_c4.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ArchimedeanCompact_GrpEqMemArchCompact
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_13.hex_1f.Thm_GroundTheory_Automorphic_AutomorphicForm_height_inv
import Theorems.hex_c6.hex_e9.Thm_GroundTheory_Automorphic_AutomorphicForm_height_pos
import Theorems.hex_a5.hex_75.Thm_GroundTheory_Automorphic_AutomorphicForm_locHeight_pos
import Theorems.hex_1f.hex_f1.Thm_GroundTheory_Automorphic_AutomorphicForm_norm_apply_le_locHeight
import Theorems.hex_53.hex_fd.Thm_GroundTheory_Automorphic_AutomorphicForm_one_le_finprod_locHeight
import Theorems.hex_25.hex_2c.Thm_GroundTheory_Automorphic_AutomorphicForm_one_le_height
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
section
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open scoped ContDiff Topology
namespace UpperTheory.V.Cm
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
omit [NumberField E] in
private theorem norm_ringEquiv (w : InfinitePlace E) (z : w.Completion) :
    ‖InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w) z‖ = ‖z‖ :=
  (InfinitePlace.Completion.isometry_extensionEmbedding w).norm_map_of_map_zero (map_zero _) z
omit [IsTotallyComplex E] in
private theorem norm_le_ht (y : GL (Fin a) (Cinf E)) :
    ‖toL y.val‖ ≤ GlobalTheory.CuspRep.height y ∧ ‖toL (y⁻¹).val‖ ≤ GlobalTheory.CuspRep.height y ∧
      GlobalTheory.CuspRep.height y ≤ 1 + ‖toL y.val‖ + ‖toL (y⁻¹).val‖ := by
  have n1 := norm_nonneg (toL y.val)
  have n2 := norm_nonneg (toL (y⁻¹).val)
  refine ⟨?_, ?_, ?_⟩ <;> first | (unfold GlobalTheory.CuspRep.height; linarith) | fail
omit [IsTotallyComplex E] in
private theorem loc_le_height (g : GA E a) (w : InfinitePlace E) :
    locHeight (Reduction.infAt w g) ≤ AutomorphicForm.height g := by
  classical
  refine (le_self_pow₀ (one_le_locHeight _) (InfinitePlace.mult_pos (w := w)).ne').trans (le_trans ?_
    (le_mul_of_one_le_right (zero_le_one.trans (one_le_prod_locHeight g)) (one_le_finprod_locHeight g)))
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w)]
  exact le_mul_of_one_le_right (pow_nonneg (locHeight_pos _).le _) (Finset.prod_induction _ (fun x : ℝ => 1 ≤ x)
    (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun _ _ => one_le_pow₀ (one_le_locHeight _))
private theorem norm_le_height (g : GA E a) :
    ‖toL (GeneralLinearGroup.map (pInf E) g).val‖ ≤ AutomorphicForm.height g := by
  have h0 : 0 ≤ AutomorphicForm.height g := (height_pos g).le
  refine (pi_norm_le_iff_of_nonneg h0).2 fun i => (pi_norm_le_iff_of_nonneg h0).2 fun j =>
    (pi_norm_le_iff_of_nonneg h0).2 fun w => ?_
  exact (norm_ringEquiv w ((g.val i j).1 w)).le.trans ((norm_apply_le_locHeight _ i j).trans (loc_le_height g w))
end UpperTheory.V.Cm
end
end

set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open scoped ContDiff Topology
open UpperTheory UpperTheory.V UpperTheory.V.Cm
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace UpperTheory.V.Cm
theorem _root_.solution (g : GA E a) :
    GlobalTheory.CuspRep.height (GeneralLinearGroup.map (pInf E) g) ≤ 3 * AutomorphicForm.height g := by
  have h1 := norm_le_height g
  have h2 := norm_le_height g⁻¹
  rw [height_inv, map_inv] at h2
  have h3 := AutomorphicForm.one_le_height g
  linarith [(norm_le_ht (GeneralLinearGroup.map (pInf E) g)).2.2]
end UpperTheory.V.Cm
