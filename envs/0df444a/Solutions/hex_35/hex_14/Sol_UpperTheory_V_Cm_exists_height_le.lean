-- Prove2me | solution 1 for UpperTheory.V.Cm.exists_height_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T22:23:15.289051+00:00
-- url     : https://prove2.me/submissions/ea79a46d-d762-49ff-a862-3ed070807459

import Definitions.hex_a9.hex_16.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ArchimedeanCompact_InfEmbGrpEq
import Definitions.hex_c4.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ArchimedeanCompact_GrpEqMemArchCompact
import Theorems.hex_99.hex_7f.Thm_UpperTheory_V_Cm_infAt_infGL
import Theorems.hex_4d.hex_f0.Thm_UpperTheory_V_Cm_finAt_infGL
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_03.hex_83.Thm_GroundTheory_Automorphic_AutomorphicForm_locHeight_le
import Theorems.hex_fb.hex_11.Thm_GroundTheory_Automorphic_AutomorphicForm_locHeight_one
import Theorems.hex_a5.hex_75.Thm_GroundTheory_Automorphic_AutomorphicForm_locHeight_pos
import Theorems.hex_25.hex_2c.Thm_GroundTheory_Automorphic_AutomorphicForm_one_le_height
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
private theorem ent (y : GL (Fin a) (Cinf E)) (w : InfinitePlace E) (i j : Fin a) :
    ‖(Reduction.infAt w (infGL E a y) : Matrix (Fin a) (Fin a) w.Completion) i j‖ ≤ ‖toL y.val‖ := by
  rw [infAt_infGL, ← norm_ringEquiv, RingEquiv.apply_symm_apply]
  exact (norm_le_pi_norm (y.val i j) w).trans ((norm_le_pi_norm (toL y.val i) j).trans (norm_le_pi_norm (toL y.val) i))
end UpperTheory.V.Cm
end
end

set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open scoped ContDiff Topology
open UpperTheory UpperTheory.V UpperTheory.V.Cm
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
variable (E a)
namespace UpperTheory.V.Cm
theorem _root_.solution : ∃ N : ℕ, ∀ y : GL (Fin a) (Cinf E),
    AutomorphicForm.height (infGL E a y) ≤ GlobalTheory.CuspRep.height y ^ N := by
  refine ⟨∑ w : InfinitePlace E, w.mult, fun y => ?_⟩
  unfold AutomorphicForm.height
  rw [finprod_eq_one_of_forall_eq_one fun v => by rw [finAt_infGL, locHeight_one], mul_one,
    ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod (fun w _ => (pow_pos (locHeight_pos _) _).le) fun w _ =>
    pow_le_pow_left₀ (locHeight_pos _).le ?_ _
  refine locHeight_le (GlobalTheory.CuspRep.one_le_height y) (fun i j => (ent y w i j).trans (norm_le_ht y).1) fun i j => ?_
  have := ent y⁻¹ w i j
  rw [map_inv, Reduction.infAt_inv] at this
  exact this.trans (norm_le_ht y).2.1
end UpperTheory.V.Cm
