-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_generatedV_idealOver_5520856d0059
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:55:13.900388+00:00
-- url     : https://prove2.me/submissions/1131e9de-f6df-4ddf-8f7a-72e80b8a8e84

import Mathlib
import Definitions.hex_02.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPerturb
import Definitions.hex_39.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenOnFibres
import Theorems.hex_9c.hex_f7.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_exists_fracData_of_mem_chartRingZ_c22acaddc77c
import Theorems.hex_7d.hex_76.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_fracData_shift_566e957d662f
import Theorems.hex_46.hex_72.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_prod_zpow_neg_mul_7bff5bf019f7
import Theorems.hex_c1.hex_9d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_IsRep_congr_val_078b884463ac
import Theorems.hex_4b.hex_59.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_IsRep_unique_132ff10800f9
import Theorems.hex_ca.hex_df.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_IsRep_mul_e9cf23a6149a
import Theorems.hex_16.hex_da.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_IsRep_one_8cdc6b0c1c43
import Theorems.hex_df.hex_6c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_IsRep_sum_c80e8c537ba2
import Theorems.hex_bd.hex_4d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_IsRep_mem_locPart_479f3405b0be
import Theorems.hex_a0.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_subsingleton_loc_1a24d5a091bb
import Theorems.hex_64.hex_61.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_cellChart_mem_d182b281da33
import Theorems.hex_56.hex_8c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_cmon_mem_2a2df3a9625f
import Theorems.hex_05.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_secCoch_spec_572b5ff79899
import Theorems.hex_f5.hex_50.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_secCoch_mem_a5e5b98ba3f9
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GenOnFibres
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω] {y : (Σ k, ι k) → Ω} {S : Type} [CommRing S]
variable [LinearOrder K] [∀ k, LinearOrder (ι k)]
variable (S)
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.GenOnFibres
theorem _root_.solution {a : K → ℤ} {n : ℕ} {w : Fin n → Ω} (hw : ∀ j, w j ∈ chartLat y a 1)
    (hg : KH.GeneratesOn y a w) : KH.GeneratedV S (idealOver y S) a := by
  intro I
  by_cases hz : ∃ k, y ⟨k, cellChart I k⟩ = 0
  · obtain ⟨k, h0⟩ := hz
    haveI := subsingleton_loc (S := S) (cellChart_mem I k) h0
    exact ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, fun j => j.elim0, Subsingleton.elim _ _⟩
  · push_neg at hz
    obtain ⟨u, hu, hsum⟩ := hg (cellChart I) hz
    have hU : ∀ j, ∃ x, IsRep y S (KH.cellMon S I.1) x (cellChart I)
        (u j * ∏ k, y ⟨k, cellChart I k⟩ ^ (-a k)) (-a) := by
      intro j
      obtain ⟨e, F, hF⟩ := exists_fracData_of_mem_chartRingZ y _ hz (hu j)
      have hval : (u j * ∏ k, y ⟨k, cellChart I k⟩ ^ (-a k)) * ∏ k, y ⟨k, cellChart I k⟩ ^ (-(-a) k) = u j := by
        simp only [Pi.neg_apply, neg_neg]
        rw [mul_assoc, prod_zpow_neg_mul y _ hz a, mul_one]
      refine ⟨_, _, _, fracData_shift y _ hz (-a) (hval ▸ hF), cmon_mem S (cellChart_mem I) _, rfl⟩
    choose U hU using hU
    refine ⟨n, fun j => secCoch y S (w j) a, U, fun j => secCoch_mem (hw j), fun j => (hU j).mem_locPart, ?_⟩
    have hterm : ∀ j ∈ Finset.univ, IsRep y S (KH.cellMon S I.1) (U j * secCoch y S (w j) a I) (cellChart I)
        (u j * (w j * ∏ k, y ⟨k, cellChart I k⟩ ^ (-a k))) 0 := by
      intro j _
      have h := (hU j).mul (secCoch_spec (hw j) I hz)
      rw [neg_add_cancel] at h
      exact h.congr_val (by ring)
    have h := IsRep.sum Finset.univ _ _ hterm
    rw [hsum] at h
    exact h.unique (IsRep.one (c := cellChart I))
end GroundTheory.Heights₂.Heights.HilbertSamuel.GenOnFibres
