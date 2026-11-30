-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_aeval_homog_e217b6fb2c16
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:23:11.021569+00:00
-- url     : https://prove2.me/submissions/ea5da426-fde7-4afb-8432-72f777ff9765

import Mathlib
import Definitions.hex_0e.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsDehomCharpolyForms
import Definitions.hex_aa.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPullFormsGeneric
import Definitions.hex_ba.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PDehomCharpolyForms
import Theorems.hex_9b.hex_21.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_sum_homogeneousComponent_range_9356417e7545
import Theorems.hex_e9.hex_34.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_aeval_div_of_isHomogeneous_66bb37b71342
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.DehomCharpolyForms
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.DehomCharpolyForms
theorem _root_.solution {Ω : Type} [Field Ω] [CharZero Ω] {D : ℕ} (l : Fin (D + 1) → Ω) (k : Fin (D + 1))
    (hk : l k ≠ 0) (G : MvPolynomial (Fin (D + 1)) ℚ) {N : ℕ} (hN : G.totalDegree ≤ N) :
    aeval l (homog k N G) = l k ^ N * aeval (fun i => l i / l k) G := by
  conv_rhs => rw [← sum_homogeneousComponent_range G hN]
  simp only [homog, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have he' : e ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp he)
  have hpow : l k ^ N = l k ^ (N - e) * l k ^ e := by rw [← pow_add, Nat.sub_add_cancel he']
  rw [aeval_div_of_isHomogeneous l k (homogeneousComponent_isHomogeneous e G), map_mul, map_pow, aeval_X, hpow,
    inv_pow]
  field_simp
end GroundTheory.Heights₂.Heights.HilbertSamuel.DehomCharpolyForms
