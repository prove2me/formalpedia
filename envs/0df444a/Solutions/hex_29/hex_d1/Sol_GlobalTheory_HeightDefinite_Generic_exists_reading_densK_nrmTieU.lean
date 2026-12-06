-- Prove2me | solution 1 for GlobalTheory.HeightDefinite.Generic.exists_reading_densK_nrmTieU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T18:47:49.218225+00:00
-- url     : https://prove2.me/submissions/15735016-2974-4379-a845-c283e851ef09

import Mathlib
import Definitions.hex_c4.hex_32.Def_Formalism_LocalToGlobal_ProjectiveLattices_AxHLAM
import Definitions.hex_a3.hex_9d.Def_Formalism_LocalToGlobal_ProjectiveLattices_SupPTGePf
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_25.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_BaseNorm
import Definitions.hex_c6.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_Reframe
import Definitions.hex_5a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LawsFieldsSeparately
import Definitions.hex_94.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFramedPointBaseChangeAlgebraMap
import Definitions.hex_f5.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_PointwiseNormSectionEqFlagDomainNorm
import Definitions.hex_b5.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FrameNormConjugatePointsEqPointwise
import Definitions.hex_23.hex_00.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsCuspRestrictCompInt
import Definitions.hex_1c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NumericalConsequencesOfPins
import Definitions.hex_25.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PnContinuous
import Definitions.hex_03.hex_44.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsReadingDensKNrmTieU
import Theorems.hex_2c.hex_d2.Thm_GlobalTheory_HeightDefinite_Generic_supPTGe_of_fnPin
import Theorems.hex_df.hex_1b.Thm_GlobalTheory_HeightDefinite_Generic_exists_frame
import Theorems.hex_b1.hex_ef.Thm_Formalism_L2_PjFree_cusp_le_sec
import Theorems.hex_e2.hex_12.Thm_Formalism_L2_PjFree_goodEmb_goodOf
import Theorems.hex_35.hex_92.Thm_Formalism_L2_Pj_cusp_le_sec
import Theorems.hex_76.hex_d6.Thm_Formalism_L2_Pj_dom_wtA
import Theorems.hex_f3.hex_93.Thm_Formalism_L2_Pj_goodEmb_goodOf
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_6d.hex_6f.Thm_GlobalTheory_DescentPairing_exists_frame
import Theorems.hex_e6.hex_10.Thm_GlobalTheory_FrameNorm_fnConj_valAtCx_nrmC_eq_ptNorm
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_b1.hex_83.Thm_GlobalTheory_PeriodOnto_exists_frame
import Theorems.hex_e4.hex_30.Thm_GlobalTheory_PinNum_numerics_of_pins
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_75.hex_07.Thm_GlobalTheory_VeryAmplePow_exists_frame
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.HeightDefinite GlobalTheory.HeightDefinite.Generic
namespace GlobalTheory.HeightDefinite.Generic
theorem _root_.solution : ∀ (D : D7) (T : Core D) (h : LawsCore T) (j : ℕ) (hj : InR D j), ∀ (fn : ∀ σ : T.Q.c.F →+* ℂ, FrPt (T.Q.Xo j) T.Q.c (CAt σ) → Ix (T.Q.Dw j) → ℝ), GlobalTheory.FrameNorm.FnPin (fun σ => Formalism.L2.PjFree.Unf.ofPj (T.U j σ)) (xiR D) fn → ∀ (hG : GenFrEx (T.Q.Xo j) T.Q.c) (yP : ∀ Z : Comp (T.Q.Xo j) T.Q.c, ∀ P : Om Z →+* ℂ, FrPt (T.Q.Xo j) T.Q.c (CAt (sgOf P))), (∀ Z, CBase hG Z (yP Z)) → ∃ pt : ∀ (Z : Comp (T.Q.Xo j) T.Q.c) (P : Om Z →+* ℂ), SupPtAt (Tc := T) j (goodOf T.Q.c (sgOf P)), (∀ (Z : Comp (T.Q.Xo j) T.Q.c) (P : Om Z →+* ℂ) a n, Dom a n → ∀ F ∈ sec (T.Q.Xo j) T.Q.c a n, nrmC fn (yP Z) (wtZ a n) (valC hG a n F Z) P = recNrm (T.U j (goodOf T.Q.c (sgOf P))) (xiR D) a n F (pt Z P).1 (pt Z P).2.1) ∧ (∀ ka : WeightFamilies.Wt D j, DensK h j hG ka pt) ∧ ∀ (N : ℕ) (wR : Fin (N + 1) → T.R j) (uL : WtR D.host.E) (etR : T.R j) (uet : WtR D.host.E), Dom uL.1 uL.2 → Dom uet.1 uet.2 → (∀ k, wR k ∈ sec (T.Q.Xo j) T.Q.c uL.1 uL.2) → etR ∈ sec (T.Q.Xo j) T.Q.c uet.1 uet.2 → NrmTieU hG fn yP (T.U j) (xiR D) wR uL etR uet := by
  intro D T h j hj fn hfn hG yP hyP
  have hx : 0 < xiR D := (GlobalTheory.PinNum.numerics_of_pins D T.Q h.pins).2.2.2.1
  have hU := h.unf j hj
  have h3 := (GlobalTheory.FrameNorm.fnConj_valAtCx_nrmC_eq_ptNorm _ _ _ _ (T.Q.Xo j) T.Q.c _
    (fun σ => Formalism.L2.PjFree.Unf.ofPj (T.U j σ)) hU (xiR D) fn hx hfn hG yP hyP).2.2
  choose k x hkx using fun (Z : Comp (T.Q.Xo j) T.Q.c) (P : Om Z →+* ℂ) =>
    exists_frame (T.U j) hU (xiR D) fn hx hfn (sgOf P) (yP Z P)
  have key : ∀ (Z : Comp (T.Q.Xo j) T.Q.c) (P : Om Z →+* ℂ) a n, Dom a n → ∀ F ∈ sec (T.Q.Xo j) T.Q.c a n,
      nrmC fn (yP Z) (wtZ a n) (valC hG a n F Z) P =
        recNrm (T.U j (goodOf T.Q.c (sgOf P))) (xiR D) a n F (k Z P) (x Z P).1 :=
    fun Z P a n hd F hF => (h3 Z P a n F hF).trans (hkx Z P a n hd F hF)
  refine ⟨fun Z P => ⟨k Z P, ⟨(x Z P).1, (x Z P).2⟩⟩, key, fun ka Z F hF hev => ?_,
    fun N wR uL etR uet hL he hw het Z P => ?_⟩
  · obtain ⟨F', hF', hne, hsup⟩ := supPTGe_of_fnPin D T h j hj fn hfn hG yP hyP ka Z F hF hev
    refine ⟨F', hF', hne, fun sg => (hsup sg).trans (le_of_eq ?_)⟩
    exact iSup_congr fun P => key Z P _ _ (dom_wtA ka) _ (cusp_le_sec _ _ _ _ _ (cutR_le T.C j ka F.2))
  · exact ⟨goodOf T.Q.c (sgOf P), goodEmb_goodOf _ _, k Z P, (x Z P).1, (x Z P).2,
      fun i => key Z P _ _ hL _ (hw i), (key Z P _ _ he _ het).le⟩
end GlobalTheory.HeightDefinite.Generic
