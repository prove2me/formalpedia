-- Prove2me | solution 1 for GlobalTheory.HeightCounting.Fin3.twistDataAgreeAcrossCoefficients_localized
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T07:03:37.224275+00:00
-- url     : https://prove2.me/submissions/2ef3d9c4-4bd3-4ec1-a7eb-050cf62660bf

import Mathlib
import Definitions.hex_7b.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SettingsFormsExistList
import Definitions.hex_25.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CenUsedOfCenReal
import Definitions.hex_d9.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NonzeroIndexPlacesTransferAlongSameFiniteGroup
import Definitions.hex_83.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistDataAgreeAcrossCoefficientsLocalized
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_2c.hex_d8.Thm_Formalism_L2_Col_SameAt_refl
import Theorems.hex_96.hex_c9.Thm_Formalism_L2_NG_AlgWt_Iso_refl
import Theorems.hex_75.hex_82.Thm_Formalism_L2_NG_IsoRep_refl
import Theorems.hex_34.hex_d5.Thm_Formalism_MainNotions_PlaneGram_TwistData_SameBlockAlt_refl
import Theorems.hex_91.hex_c3.Thm_GlobalTheory_ArcQ_ThMul_refl
import Theorems.hex_54.hex_6c.Thm_GlobalTheory_CuspMult_IsFinIso_refl
import Theorems.hex_32.hex_1a.Thm_GlobalTheory_EX_Pt_Same_refl
import Theorems.hex_df.hex_e6.Thm_GlobalTheory_FrameGen_Rel_refl
import Theorems.hex_d1.hex_18.Thm_GlobalTheory_FramedBaseChange_refl
import Theorems.hex_32.hex_95.Thm_GlobalTheory_GalChar_IsGal_side
import Theorems.hex_9c.hex_3a.Thm_GlobalTheory_GeoGraft_Keeps_refl
import Theorems.hex_7a.hex_d4.Thm_GlobalTheory_HermLB_Isometric_refl
import Theorems.hex_80.hex_28.Thm_GlobalTheory_JetSer_Related_refl
import Theorems.hex_92.hex_61.Thm_GlobalTheory_LocalQuad_HermClass_Congr_refl
import Theorems.hex_ba.hex_90.Thm_GlobalTheory_PolFibre_refl
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_e5.hex_65.Thm_GlobalTheory_TwistChoice_SameExport_refl
import Theorems.hex_f3.hex_bb.Thm_GlobalTheory_TwistChoice_SameField_refl
import Theorems.hex_61.hex_cb.Thm_GlobalTheory_UU_PullB_refl
import Theorems.hex_7d.hex_23.Thm_GlobalTheory_Vert_VertDiv_IsIsom_refl
import Theorems.hex_30.hex_56.Thm_GlobalTheory_ZM_TMap_refl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Fin3
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR Formalism.IndefR.NX NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top
  GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.Mem.R3.Tr GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000
variable {hL : GlobalTheory.Published.LocalLanglandsGL} {K : Ctx} {B : Base} {f : Fr B.toPre} {T : TwDat B} {w : ColW B f T} {P : Pre2 K w}
variable {x : St P} (L : LocAll (lay0 (Dof x)))
variable (l : LC hL x)
namespace GlobalTheory.HeightCounting.Fin3
theorem _root_.solution : GlobalTheory.TwistChoice.TwistDataAgreeAcrossCoefficients (Dof x).ntw (DL x L).ntw :=
  ⟨(HEq.refl (Dof x).ntw.cc), (HEq.refl (Dof x).ntw.Tw), (HEq.refl (Dof x).ntw.l),
    (HEq.refl (Dof x).ntw.O0), (HEq.refl (Dof x).ntw.crO0), (HEq.refl (Dof x).ntw.algO0),
    (HEq.refl (Dof x).ntw.topO0), (HEq.refl (Dof x).ntw.O), (HEq.refl (Dof x).ntw.crO),
    (HEq.refl (Dof x).ntw.algO), (HEq.refl (Dof x).ntw.Ok), (HEq.refl (Dof x).ntw.crOk),
    (HEq.refl (Dof x).ntw.algOk), (HEq.refl (Dof x).ntw.zk), (HEq.refl (Dof x).ntw.pD),
    (HEq.refl (Dof x).ntw.chi1), (HEq.refl (Dof x).ntw.Sig), (HEq.refl (Dof x).ntw.finSig),
    (HEq.refl (Dof x).ntw.jS), (HEq.refl (Dof x).ntw.side), (HEq.refl (Dof x).ntw.rhoS),
    (HEq.refl (Dof x).ntw.S0), (HEq.refl (Dof x).ntw.hEig), (HEq.refl (Dof x).ntw.abelian₂),
    (HEq.refl (Dof x).ntw.sideL), (HEq.refl (Dof x).ntw.RCG), (HEq.refl (Dof x).ntw.grpRCG),
    (HEq.refl (Dof x).ntw.finRCG), (HEq.refl (Dof x).ntw.art), (HEq.refl (Dof x).ntw.th)⟩
end GlobalTheory.HeightCounting.Fin3
