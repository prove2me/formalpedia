-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesTelescope_top_sub_top_5ba90c072fad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:19:18.887404+00:00
-- url     : https://prove2.me/submissions/0fac2fb8-ad47-44c9-a22a-e719207d2abe

import Mathlib
import Definitions.hex_2d.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsStokesStep
import Definitions.hex_eb.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ATeleSt
import Definitions.hex_9c.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PStokesTelescope
import Theorems.hex_18.hex_82.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesTelescope_ptsIntegral_congr_g_b177ac423d05
import Theorems.hex_6c.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesTelescope_ratio_smooth_62e22f4a5cbf
import Theorems.hex_d1.hex_97.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesTelescope_fam_degZero_ff14df3609b4
import Theorems.hex_d0.hex_22.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesTelescope_fam_congr_blocks_d3122d79b631
import Theorems.hex_81.hex_e4.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesTelescope_fam_succAbove_8a60601df750
import Theorems.hex_03.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesTelescope_fam_smooth_4f44fee2d3cf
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
import Theorems.hex_bb.hex_f6.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_fam_degZero
import Theorems.hex_30.hex_fa.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_tele_comp_perm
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
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.LowerBoundFree.StokesTelescope
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {I : Ideal (MRing ι) → (n : ℕ) → (Fin n → HermLine ι) → ℝ}
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.StokesTelescope
theorem _root_.solution (hI : IsIntersectionFamily I) {P : Ideal (MRing ι)} {n : ℕ} (hP : IsArithVar P (n + 1))
    {A A' : HermLine ι} (hA : IsSmoothHerm A) (hA' : IsSmoothHerm A') (ha : A'.a = A.a) :
    I P (n + 1) (fun _ => A') - I P (n + 1) (fun _ => A) = ∑ i ∈ Finset.range (n + 1),
      ptsIntegral P (stokesMixPot A A' n i) (fun z => Real.log (A'.h z) - Real.log (A.h z)) := by
  classical
  have hsymm := hI.1
  have hadd := hI.2.1
  have hR := ratio_smooth ha hA hA'
  have htel := Finset.sum_range_sub (fun i => I P (n + 1) (fam A A' (n + 1) i)) (n + 1)
  have hT0 : fam A A' (n + 1) 0 = fun _ => A := by
    funext j
    simp [fam]
  have hT1 : fam A A' (n + 1) (n + 1) = fun _ => A' := by
    funext j
    simp [fam, j.isLt]
  simp only [hT0, hT1] at htel
  rw [← htel]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  have hLs := fam_smooth hA hA' n i
  have e1 : I P (n + 1) (fam A A' (n + 1) (i + 1)) = I P (n + 1) (Fin.snoc (fam A A' n i) A') := by
    have h := hsymm _ _ (fam A A' (n + 1) (i + 1)) (tele_perm ⟨i, hi⟩) hP (fam_smooth hA hA' _ _)
    have hv1 : fam A A' (n + 1) (i + 1) ⟨i, hi⟩ = A' := by
      simp [fam]
    rw [tele_comp_perm, fam_succAbove A A' n i hi (i + 1) (Or.inr rfl), hv1] at h
    exact h.symm
  have e0 : I P (n + 1) (fam A A' (n + 1) i) = I P (n + 1) (Fin.snoc (fam A A' n i) A) := by
    have h := hsymm _ _ (fam A A' (n + 1) i) (tele_perm ⟨i, hi⟩) hP (fam_smooth hA hA' _ _)
    have hv0 : fam A A' (n + 1) i ⟨i, hi⟩ = A := by
      simp [fam]
    rw [tele_comp_perm, fam_succAbove A A' n i hi i (Or.inl rfl), hv0] at h
    exact h.symm
  have hAR : IsSmoothHerm (A.tensor (ratio A A' ha)) := hA.mul hR
  have hN' : I P (n + 1) (Fin.snoc (fam A A' n i) A') =
      I P (n + 1) (Fin.snoc (fam A A' n i) (A.tensor (ratio A A' ha))) := by
    refine fam_congr_blocks hI hP _ hLs hA' hAR ?_ ?_
    · show A'.a = A.a + 0
      rw [ha, add_zero]
    · intro z hz
      show A'.h z = A.h z * (A'.h z / A.h z)
      rw [mul_div_cancel₀ _ (A.pos z hz).ne']
  rw [e1, e0, hN', hadd _ _ _ _ _ hP hLs hA hR, add_sub_cancel_left,
    fam_degZero hI hP _ hLs _ hR rfl]
  have hpot : (fun j z => Real.log ((fam A A' n i j).h z)) = stokesMixPot A A' n i := by
    funext j z
    simp only [fam, stokesMixPot]
    split_ifs <;> rfl
  rw [hpot]
  refine ptsIntegral_congr_g P _ fun z hz => ?_
  show Real.log (A'.h z / A.h z) = _
  rw [Real.log_div (A'.pos z hz.1).ne' (A.pos z hz.1).ne']
end GroundTheory.Heights₂.Heights.LowerBoundFree.StokesTelescope
