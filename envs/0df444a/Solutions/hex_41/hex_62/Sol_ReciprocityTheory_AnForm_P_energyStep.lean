-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.energyStep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T17:08:47.669351+00:00
-- url     : https://prove2.me/submissions/03c1050e-d931-4ce3-8115-a91631d98ad2

import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_f4.hex_78.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffFubiniStudyRatioCompChart0
import Definitions.hex_58.hex_e6.Def_ReciprocityTheory_AnalyticForms_LeviForms_Energy
import Theorems.hex_84.hex_42.Thm_ReciprocityTheory_AnForm_P_mixFam_succ
import Theorems.hex_07.hex_a3.Thm_ReciprocityTheory_AnForm_P_mInt_update_add
import Theorems.hex_96.hex_f7.Thm_ReciprocityTheory_AnForm_P_mInt_update_nonpos
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_ff.hex_38.Thm_ReciprocityTheory_AnForm_M_isPotentialAdd
import Theorems.hex_e5.hex_2a.Thm_ReciprocityTheory_AnForm_M_isPotential_ofFun
import Theorems.hex_0a.hex_18.Thm_ReciprocityTheory_AnForm_M_projLine_continuous_of_smooth
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P
open MeasureTheory ReciprocityTheory.AnForm.M FinHolAtlas
noncomputable section
namespace ReciprocityTheory.AnForm.P
theorem _root_.solution : EnergyStepStatement := by
  intro e X _ _ _ A Φ w hΦ hw hΦp hΦwp i hi
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  have hi' : i < e' + 1 := by omega
  obtain ⟨hupd, hposition⟩ := mixFam_succ Φ w i hi'
  have hwP : IsPotential A (LocPot.ofFun w) := isPotential_ofFun A w hw
  have hΦw : IsPotential A (Φ + LocPot.ofFun w) := isPotentialAdd A _ _ hΦ hwP
  have hF : ∀ k, IsPotential A (mixFam (e' + 1) i Φ w k) := by
    intro k; simp only [mixFam]; split_ifs
    · exact hΦw
    · exact hΦ
  have hFp : ∀ k, IsPsh A (mixFam (e' + 1) i Φ w k) := by
    intro k; simp only [mixFam]; split_ifs
    · exact hΦwp
    · exact hΦp
  rw [hupd, mInt_update_add A _ _ Φ (LocPot.ofFun w) hF hΦ hwP w (projLine_continuous_of_smooth A hw)]
  have h1 : Function.update (mixFam (e' + 1) i Φ w) ⟨i, hi'⟩ Φ = mixFam (e' + 1) i Φ w := by
    exact Function.update_eq_self_iff.2 hposition.symm
  rw [h1]
  have h2 := mInt_update_nonpos A (mixFam (e' + 1) i Φ w) ⟨i, hi'⟩ w hw hF (fun k _ => hFp k)
  linarith
end ReciprocityTheory.AnForm.P
