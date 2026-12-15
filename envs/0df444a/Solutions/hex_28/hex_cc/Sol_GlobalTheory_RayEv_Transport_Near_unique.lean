-- Prove2me | solution 1 for GlobalTheory.RayEv.Transport.Near.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-15T22:26:27.401099+00:00
-- url     : https://prove2.me/submissions/f333fac3-7282-4f9e-939f-3127fc52499d

import Mathlib
import Definitions.hex_25.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RosLevel
import Definitions.hex_c3.hex_d1.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_PreUniformization
import Definitions.hex_1c.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfSectionRing
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_44.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGeneratingFramesComplete
import Definitions.hex_12.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FramesGeneratingAtPointStatement
import Definitions.hex_d9.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JetEvaluationPowerSeriesStatement
import Definitions.hex_40.hex_a4.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_JetSubstPSEqJetMap
import Definitions.hex_8b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValidGaugeImpliesValid
import Theorems.hex_01.hex_1d.Thm_GlobalTheory_RayEv_Transport_exists_refine
import Theorems.hex_25.hex_16.Thm_GlobalTheory_RayEv_Transport_pt_pull
import Theorems.hex_66.hex_ce.Thm_GlobalTheory_RayEv_Transport_pt_unique
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_6a.hex_0b.Thm_GlobalTheory_Ex_GtValues_pt_unique
import Theorems.hex_db.hex_ff.Thm_GlobalTheory_Ex_NumOf_pt_unique
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_b7.hex_08.Thm_GlobalTheory_FullSpread_GeomAt_push
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_96.hex_17.Thm_GlobalTheory_ModFam_IsLev_push
import Theorems.hex_7a.hex_31.Thm_GlobalTheory_Reg_PChart_exists_refine
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_73.hex_af.Thm_GlobalTheory_TorsionSections_SecCond_push
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_c9.hex_a4.Thm_GlobalTheory_ZM_FamOf_pt_unique
import Theorems.hex_9f.hex_c1.Thm_GlobalTheory_ZM_FamilyScheme_pt_unique
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR (pGl fGl)
open Formalism.L2.Pj GlobalTheory.RayEv GlobalTheory.FormalPoint GlobalTheory.AdicColimit
open GlobalTheory.TorusInvariance (wVal)
open GlobalTheory.EndRosati (push)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.RayEv GlobalTheory.RayEv.Transport
open GlobalTheory.TorusModel
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] {D : DegData R (maximalIdeal R)}
  {A : PolAV (Sp (FractionRing R))} {G : Over (Sp R)} [GrpObj G] [IsCommMonObj G] (U : UnifPre (maximalIdeal R) D A G)
  {O : Type} [CommRing O] [StarRing O] [Module O D.toPre.X] {oa : D.toPre.OAct O} (Y : Ray oa)
variable {U Y}
variable [IsNoetherianRing R] [hc : IsAdicComplete (maximalIdeal R) R]
namespace GlobalTheory.RayEv.Transport
namespace Near
theorem _root_.solution {Z : Over (Sp R)} {x : Z ⟶ Y.H} {x' x'' : Z ⟶ G} (h : Near U Y x x') (h' : Near U Y x x'') :
    x' = x'' := by
  obtain ⟨T, hT, k, w, w', hw, e, rfl⟩ := h
  obtain ⟨T₂, hT₂, k₂, w₂, w₂', hw₂, e₂, rfl⟩ := h'
  obtain ⟨T₃, _, p₁, p₂, l, h₁, rfl, rfl⟩ := exists_refine (e.trans e₂.symm)
  rw [Category.assoc, Category.assoc, pt_unique (pt_pull p₁ hw) (h₁ ▸ pt_pull p₂ hw₂)]
end Near
end GlobalTheory.RayEv.Transport
