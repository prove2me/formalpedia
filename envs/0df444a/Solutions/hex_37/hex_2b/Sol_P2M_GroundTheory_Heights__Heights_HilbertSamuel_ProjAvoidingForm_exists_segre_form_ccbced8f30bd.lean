-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjAvoidingForm_exists_segre_form_ccbced8f30bd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:43:39.025194+00:00
-- url     : https://prove2.me/submissions/f53525a0-00af-4810-a34e-5df807953c6a

import Mathlib
import Definitions.hex_e7.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSegreArith
import Definitions.hex_27.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_LemCone
import Definitions.hex_8e.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGoodB
import Definitions.hex_62.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ExistsHomogeneousComponentNeZero
import Theorems.hex_e7.hex_5d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjAvoidingForm_exists_segre_prod_b11cbca901f0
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.ProjAvoidingForm
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω]
variable [CharZero Ω]
variable [DecidableEq K]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ProjAvoidingForm
theorem _root_.solution {f : MRing ι} {df : K → ℕ} (hf : IsMultiHomog f df) (c : (k : K) → ι k) :
    ∃ F : MvPolynomial (Ix ((k : K) → ι k)) ℤ, F.IsHomogeneous (∑ k, df k) ∧
      segreSub F = f * ∏ k, (X ⟨k, c k⟩ : MRing ι) ^ (∑ k', df k' - df k) := by
  classical
  have hle : ∀ k, df k ≤ ∑ k', df k' := fun k =>
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  have key : ∀ μ ∈ f.support, ∃ M : MvPolynomial (Ix ((k : K) → ι k)) ℤ,
      M.IsHomogeneous (∑ k, df k) ∧
        segreSub M = (∏ p, (X p : MRing ι) ^ μ p) * ∏ k, (X ⟨k, c k⟩ : MRing ι) ^ (∑ k', df k' - df k) := by
    intro μ hμ
    obtain ⟨M, hM, hMe⟩ := exists_segre_prod (∑ k, df k)
      (fun p => μ p + if p.2 = c p.1 then ∑ k', df k' - df p.1 else 0) fun k => by
        rw [Finset.sum_add_distrib, hf μ hμ k]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
        have := hle k
        omega
    refine ⟨M, hM, ?_⟩
    rw [hMe]
    simp_rw [pow_add, Finset.prod_mul_distrib]
    congr 1
    rw [Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun k _ => ?_
    simp [pow_ite]
  choose! M hM hMe using key
  refine ⟨∑ μ ∈ f.support, C (f.coeff μ) * M μ,
    IsHomogeneous.sum _ _ _ fun μ hμ => (hM μ hμ).C_mul _, ?_⟩
  rw [map_sum]
  conv_rhs => rw [f.as_sum]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  rw [map_mul, algHom_C, hMe μ hμ, monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [mul_assoc]
end GroundTheory.Heights₂.Heights.HilbertSamuel.ProjAvoidingForm
