-- Prove2me | solution 1 for GlobalTheory.Vert.Model.FlagPair.exists_rankTwo_subquotient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:45:45.793534+00:00
-- url     : https://prove2.me/submissions/7a9e5c38-fe07-4a8a-b463-ce1a57fe589d

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_47.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Adj
import Definitions.hex_46.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPairPullback
import Definitions.hex_f9.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPairTwoStepExchange
import Theorems.hex_9a.hex_7f.Thm_GlobalTheory_Vert_Flag_smallCls_root_eq_of_iso
import Theorems.hex_cb.hex_28.Thm_GlobalTheory_Vert_Model_FlagPair_cls_div_quotTwo_zero
import Theorems.hex_d6.hex_bb.Thm_GlobalTheory_Vert_Model_FlagPair_cls_div_quotTwo_one
import Theorems.hex_59.hex_9f.Thm_P2M_GlobalTheory_Vert_Model_FlagPair_gen_comm_of___4dc119c2b6a1
import Theorems.hex_aa.hex_ff.Thm_P2M_GlobalTheory_Vert_Flag_exists_quot__iso_43fec4bde1cd
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_a3.hex_a1.Thm_GlobalTheory_AugCot_map_comp
import Theorems.hex_c4.hex_c3.Thm_GlobalTheory_Conormal_map_comp
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_27.hex_e5.Thm_GlobalTheory_ModelSum_map_comp
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_Serre_Lie_map_comp
import Theorems.hex_d6.hex_33.Thm_GlobalTheory_ShFam_Pad_GenId_Bdd_symm
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_symm
import Theorems.hex_f8.hex_b0.Thm_GlobalTheory_SheafLES_map_comp
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_14.hex_7c.Thm_GlobalTheory_Vert_Flag_Adjacent_symm
import Theorems.hex_df.hex_81.Thm_GlobalTheory_Vert_Flag_SameStep_symm
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_17.hex_1c.Thm_GlobalTheory_powGr_map_comp
import Theorems.hex_45.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_FD_BlockIdentityExpansion_key
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open GlobalTheory.VB (IsVB IsSubbundle)
open GlobalTheory.CechPic
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
set_option linter.overlappingInstances false
namespace GlobalTheory.Vert.Model.FlagPair
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (p : ℕ) [Fact p.Prime] [CharZero O] [CharP (ResidueField O) p] (B : GlobalTheory.Vert.Model O) (E E' : B.X.Modules) (φ : B.GenIso E E') (r m : ℕ) (hm : m + 2 ≤ r) (P P' : GlobalTheory.Vert.Model.FlagPair φ r), P.fl.SameStep P'.fl ⟨m, by omega⟩ → P.fl.SameStep P'.fl ⟨m + 2, by omega⟩ → P.fl'.SameStep P'.fl' ⟨m, by omega⟩ → P.fl'.SameStep P'.fl' ⟨m + 2, by omega⟩ → ∃ (W W' : B.X.Modules) (ψ : B.GenIso W W') (R R' : GlobalTheory.Vert.Model.FlagPair ψ 2), ((R.toFPair p).x 0 = (P.toFPair p).x ⟨m, by omega⟩ ∧ (R.toFPair p).x' 0 = (P.toFPair p).x' ⟨m, by omega⟩ ∧ (R.toFPair p).Dv 0 = (P.toFPair p).Dv ⟨m, by omega⟩ ∧ (R.toFPair p).x 1 = (P.toFPair p).x ⟨m + 1, by omega⟩ ∧ (R.toFPair p).x' 1 = (P.toFPair p).x' ⟨m + 1, by omega⟩ ∧ (R.toFPair p).Dv 1 = (P.toFPair p).Dv ⟨m + 1, by omega⟩) ∧ ((R'.toFPair p).x 0 = (P'.toFPair p).x ⟨m, by omega⟩ ∧ (R'.toFPair p).x' 0 = (P'.toFPair p).x' ⟨m, by omega⟩ ∧ (R'.toFPair p).Dv 0 = (P'.toFPair p).Dv ⟨m, by omega⟩ ∧ (R'.toFPair p).x 1 = (P'.toFPair p).x ⟨m + 1, by omega⟩ ∧ (R'.toFPair p).x' 1 = (P'.toFPair p).x' ⟨m + 1, by omega⟩ ∧ (R'.toFPair p).Dv 1 = (P'.toFPair p).Dv ⟨m + 1, by omega⟩) := by
  intro O _ _ _ p _ _ _ B E E' φ r m hm P P' h₀ h₂ h₀' h₂'
  have key (Q : GlobalTheory.Vert.Model.FlagPair φ r) :
      ((Q.quotTwo m hm).toFPair p).x 0 = (Q.toFPair p).x ⟨m, by omega⟩ ∧
      ((Q.quotTwo m hm).toFPair p).x' 0 = (Q.toFPair p).x' ⟨m, by omega⟩ ∧
      ((Q.quotTwo m hm).toFPair p).Dv 0 = (Q.toFPair p).Dv ⟨m, by omega⟩ ∧
      ((Q.quotTwo m hm).toFPair p).x 1 = (Q.toFPair p).x ⟨m + 1, by omega⟩ ∧
      ((Q.quotTwo m hm).toFPair p).x' 1 = (Q.toFPair p).x' ⟨m + 1, by omega⟩ ∧
      ((Q.quotTwo m hm).toFPair p).Dv 1 = (Q.toFPair p).Dv ⟨m + 1, by omega⟩ :=
    ⟨Flag.smallCls_root_eq_of_iso _ _ _ _ (Q.fl.quotTwoGr₀ m hm),
      Flag.smallCls_root_eq_of_iso _ _ _ _ (Q.fl'.quotTwoGr₀ m hm),
      congrArg GlobalTheory.Vert.Model.toQ (Q.cls_div_quotTwo_zero m hm),
      Flag.smallCls_root_eq_of_iso _ _ _ _ (Q.fl.quotTwoGr₁ m hm),
      Flag.smallCls_root_eq_of_iso _ _ _ _ (Q.fl'.quotTwoGr₁ m hm),
      congrArg GlobalTheory.Vert.Model.toQ (Q.cls_div_quotTwo_one m hm)⟩
  obtain ⟨e₂, he₂⟩ := h₂.symm
  obtain ⟨e₂', he₂'⟩ := h₂'.symm
  obtain ⟨α, hα⟩ := Flag.exists_quot₂_iso P'.fl P.fl m hm h₀.symm e₂ he₂
  obtain ⟨α', hα'⟩ := Flag.exists_quot₂_iso P'.fl' P.fl' m hm h₀'.symm e₂' he₂'
  have hc : (P'.quotTwoIso m hm).hom ≫ B.genRes.map α'.hom =
      B.genRes.map α.hom ≫ (P.quotTwoIso m hm).hom := by
    rw [← cancel_epi (B.genRes.map (cokernel.π (P'.fl.step₂ m hm))),
      Model.FlagPair.π_quotTwoIso_hom_assoc, ← Functor.map_comp, hα', ← Functor.map_comp_assoc,
      hα, Functor.map_comp, Functor.map_comp_assoc, Model.FlagPair.π_quotTwoIso_hom,
      reassoc_of% (Model.FlagPair.gen_comm_of_ι P' P _ _ he₂ _ he₂')]
  exact ⟨_, _, P.quotTwoIso m hm, P.quotTwo m hm, (P'.quotTwo m hm).transportAlongIso α α' hc,
    key P, key P'⟩
end GlobalTheory.Vert.Model.FlagPair
