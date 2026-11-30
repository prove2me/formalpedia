-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_locPart_normal_08758cc7f277
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:28:26.842184+00:00
-- url     : https://prove2.me/submissions/934c3005-19c8-4e5b-9f84-bb594353ee09

import Mathlib
import Definitions.hex_50.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsReductionComplex
import Definitions.hex_b9.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PReductionComplex
import Theorems.hex_e9.hex_ff.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_span_int_induction_198808cafce4
import Theorems.hex_1a.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_ZeroOrHomog_add_3c6070472861
import Theorems.hex_a6.hex_25.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_ZeroOrHomog_neg_80b7f9aa88b0
import Theorems.hex_bd.hex_79.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_ZeroOrHomog_mul_3fcb817ee60b
import Theorems.hex_15.hex_72.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_ZeroOrHomog_congr_d5bce3c2f1d6
import Theorems.hex_58.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_quotPart_normal_dc02641d4570
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_71.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_IsRep_add_c719c188ed8b
import Theorems.hex_ca.hex_df.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_IsRep_mul_e9cf23a6149a
import Theorems.hex_6e.hex_6c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_homog_mul_21358e050720
import Theorems.hex_05.hex_20.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_homog_one_d6729e6297ae
import Theorems.hex_2f.hex_a7.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_smul_mk_f8b5b4651af7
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.FibreReduction
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
variable (y : (Σ k, ι k) → Ω) (p : ℕ)
variable {y p}
variable (y)
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.FibreReduction
theorem _root_.solution {T : Submonoid (MRingOver ℤ ι)} {a : K → ℤ}
    {x : LocalizedModule T (MRingOver ℤ ι ⧸ GenOnFibres.idealOver y ℤ)}
    (hx : x ∈ KH.locPart ι (KH.quotPart ℤ (GenOnFibres.idealOver y ℤ)) T a) :
    ∃ (F t : MRingOver ℤ ι) (e : K → ℕ) (ht : t ∈ T), IsMultiHomog t e ∧ ZeroOrHomog (a + fun k => (e k : ℤ)) F ∧
      x = LocalizedModule.mk (Ideal.Quotient.mk _ F) ⟨t, ht⟩ := by
  refine span_int_induction _ (P := fun x => ∃ (F t : MRingOver ℤ ι) (e : K → ℕ) (ht : t ∈ T),
      IsMultiHomog t e ∧ ZeroOrHomog (a + fun k => (e k : ℤ)) F ∧
        x = LocalizedModule.mk (Ideal.Quotient.mk _ F) ⟨t, ht⟩) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨m, t, e, hte, hm, rfl⟩
    obtain ⟨F, hF, rfl⟩ := quotPart_normal y hm
    exact ⟨F, t, e, t.2, hte, hF, rfl⟩
  · exact ⟨0, 1, 0, one_mem _, GenOnFibres.homog_one, Or.inl rfl, by rw [map_zero, LocalizedModule.zero_mk]⟩
  · rintro _ _ ⟨F, t, e, ht, hte, hF, rfl⟩ ⟨G, s, f, hs, hsf, hG, rfl⟩
    refine ⟨s * F + t * G, t * s, e + f, mul_mem ht hs, GenOnFibres.homog_mul hte hsf,
      ((hF.mul hsf).congr ?_).add ((hG.mul hte).congr ?_), ?_⟩
    · funext k; simp only [Pi.add_apply]; push_cast; ring
    · funext k; simp only [Pi.add_apply]; push_cast; ring
    · rw [LocalizedModule.mk_add_mk, Submonoid.smul_def, Submonoid.smul_def, GenOnFibres.smul_mk, GenOnFibres.smul_mk,
        ← map_add]
      rfl
  · rintro _ ⟨F, t, e, ht, hte, hF, rfl⟩
    exact ⟨-F, t, e, ht, hte, hF.neg, by rw [map_neg, LocalizedModule.mk_neg]⟩
end GroundTheory.Heights₂.Heights.HilbertSamuel.FibreReduction
