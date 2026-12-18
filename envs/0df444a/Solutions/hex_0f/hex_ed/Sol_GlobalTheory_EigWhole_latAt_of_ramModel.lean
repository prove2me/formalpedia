-- Prove2me | solution 1 for GlobalTheory.EigWhole.latAt_of_ramModel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T07:08:57.45387+00:00
-- url     : https://prove2.me/submissions/2005185e-b4d6-4350-ba37-1a5387fc69fc

import Mathlib
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_8e.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ReferenceMetricMulDualEqOne
import Definitions.hex_65.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ArTopTrue
import Definitions.hex_d5.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ScaleZeroComp
import Definitions.hex_1e.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialNumeratorLinearExtension
import Definitions.hex_b0.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurveClIsHomogeneous
import Definitions.hex_0e.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AwayAgree
import Definitions.hex_13.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualMapCompEpsMul
import Definitions.hex_79.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHomogeneousSides
import Theorems.hex_61.hex_c7.Thm_GlobalTheory_EigWhole_comp_eq
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_ac.hex_27.Thm_GlobalTheory_Chow_IsBlockHomogeneous_rename
import Theorems.hex_b5.hex_64.Thm_GlobalTheory_CovTop_Deep_Good_deg
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_83.hex_0a.Thm_GlobalTheory_LocM_SameFlag_trans
import Theorems.hex_98.hex_98.Thm_GlobalTheory_LocTriv_comp_eq
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_5c.hex_46.Thm_GlobalTheory_Mean4O_Setup_setB_eq
import Theorems.hex_b3.hex_5d.Thm_GlobalTheory_Published_ArCalc_arMix
import Theorems.hex_4e.hex_5e.Thm_GlobalTheory_Published_CycleHeights_arMix
import Theorems.hex_29.hex_cb.Thm_GlobalTheory_Reg_ChartCompat_comp_eq
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_27.hex_09.Thm_GlobalTheory_SS_Extends_comp_eq
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_ec.hex_d2.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_trans
import Theorems.hex_58.hex_a2.Thm_GlobalTheory_T_eigen_away_agree
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_d8.hex_71.Thm_GlobalTheory_ZV_ActsBy_comp_eq
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_b9.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_eR
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_fe.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_TB_JGPf_comp_eq
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField MvPolynomial CategoryTheory AlgebraicGeometry
open Formalism.BasicNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open GlobalTheory GlobalTheory.EigWhole
open GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Mean4 GlobalTheory.Published GlobalTheory.FlagAr
namespace GlobalTheory.EigWhole
theorem _root_.solution : RamModel → Hypotheses2 → HypothesesH → RegularAlteration → ScholzeWeinsteinB →
    PrismaticDieudonnePerfd → OnObj fun _ O _ _ _ _ => LatAt O.Y := by
  intro hM h2 hH _ _ _ D O hO _ A T H hRd B hB R hR
  rw [Setup.setB_eq O B]
  have eR : sieg O.Y (Pad.setB O.κ B) R = (arIn O.s O.Φ O.met.hm).arMix (Pad.setB O.κ B) R 1
      (X (Sum.inr (false, 2)) * DV.tagDR D.what₂.Tau O.N (curveCl D.what₂.Tau O.N O.j)) := rfl
  have eR' : (arIn O.s O.Φ O.met.hm).arMix (Pad.setB O.κ B) R 1
      (X (Sum.inr (false, 2)) * DV.tagDR D.what₂.Tau O.N (curveCl D.what₂.Tau O.N O.j)) =
      ∑ c, numL ((arIn O.s O.Φ O.met.hm).num c) (dimFl D.what₂.Tau O.N + 1)
        ((arIn O.s O.Φ O.met.hm).mixEv (Pad.setB O.κ B) R 1 c
          (X (Sum.inr (false, 2)) * DV.tagDR D.what₂.Tau O.N (curveCl D.what₂.Tau O.N O.j))) := by
    rw [ArIn.arMix, LinearMap.sum_apply]; rfl
  have eL : O.Y.arDeg (Pad.setB O.κ B) R (testF O.Y) =
      ∑ c, numL ((arIn O.s O.Φ O.met.hm).num c) (dimFl D.what₂.Tau O.N + 1)
        (rename (fun y => (arIn O.s O.Φ O.met.hm).root (ArIn.ind (Pad.setB O.κ B)) R y c) (testF O.Y)) := by
    have e0 : O.Y.arDeg (Pad.setB O.κ B) R (testF O.Y) =
        (arIn O.s O.Φ O.met.hm).arDeg (Pad.setB O.κ B) R (testF O.Y : Pol D.what₂.Tau O.N) := rfl
    have hsum : ∀ F : Pol D.what₂.Tau O.N, (arIn O.s O.Φ O.met.hm).arDeg (Pad.setB O.κ B) R F =
        ∑ c, numL ((arIn O.s O.Φ O.met.hm).num c) (dimFl D.what₂.Tau O.N + 1)
          (rename (fun y => (arIn O.s O.Φ O.met.hm).root (ArIn.ind (Pad.setB O.κ B)) R y c) F) := fun F => by
      rw [ArIn.arDeg, LinearMap.sum_apply]; rfl
    exact e0.trans (hsum _)
  rw [eR, eR', eL]
  exact Finset.sum_congr rfl fun c _ =>
    comp_eq O hM h2.p4 hH.deg hO B hB R hR c (GlobalTheory.T.eigen_away_agree D O hO _ R c)
end GlobalTheory.EigWhole
