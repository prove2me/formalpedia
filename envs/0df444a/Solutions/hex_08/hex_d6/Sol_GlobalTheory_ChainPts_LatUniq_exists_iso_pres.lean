-- Prove2me | solution 1 for GlobalTheory.ChainPts.LatUniq.exists_iso_pres
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T00:14:19.147257+00:00
-- url     : https://prove2.me/submissions/f2d73134-6ef6-41e3-a0bd-b956599bf111

import Mathlib
import Definitions.hex_6b.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTransport
import Definitions.hex_a5.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChartOfMaximal
import Definitions.hex_21.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeUniquenessOfCovering
import Theorems.hex_62.hex_05.Thm_GlobalTheory_ChainPts_LatUniq_hom_ext
import Theorems.hex_7d.hex_6f.Thm_GlobalTheory_ChainPts_LatUniq_exists_iso
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_34.hex_56.Thm_GlobalTheory_AdicColimit_IsAdicColimit_hom_ext
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_92.hex_44.Thm_GlobalTheory_CompHt_PointOver_act
import Theorems.hex_1d.hex_53.Thm_GlobalTheory_CoordToExt_exists_iso
import Theorems.hex_5a.hex_ee.Thm_GlobalTheory_CoverGlue_hom_ext
import Theorems.hex_a5.hex_46.Thm_GlobalTheory_Ex_AbPartIso_Carries_eq
import Theorems.hex_ef.hex_67.Thm_GlobalTheory_Ex_AbPartIso_exists_iso
import Theorems.hex_c9.hex_d5.Thm_GlobalTheory_Ex_AllLevels_exists_iso
import Theorems.hex_d8.hex_2e.Thm_GlobalTheory_FamSpan_exists_iso
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_5a.hex_b8.Thm_GlobalTheory_FormalExt_exists_iso
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_38.hex_0f.Thm_GlobalTheory_GenScheme_hom_ext
import Theorems.hex_47.hex_30.Thm_GlobalTheory_GenericIso_GenericRel_comm
import Theorems.hex_17.hex_ce.Thm_GlobalTheory_GenericIso_GenericRel_exists_iso
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_56.hex_53.Thm_GlobalTheory_KernelYoneda_hom_ext
import Theorems.hex_bb.hex_d2.Thm_GlobalTheory_LN_PreUnique_exists_iso
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_95.hex_0b.Thm_GlobalTheory_MapToProj_exists_iso
import Theorems.hex_6d.hex_a3.Thm_GlobalTheory_MatchCoord_MeetsOpens_hom_ext
import Theorems.hex_3b.hex_89.Thm_GlobalTheory_PointwiseRegular_hom_ext
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_21.hex_3a.Thm_GlobalTheory_ProjVar_Var_exists_iso
import Theorems.hex_91.hex_91.Thm_GlobalTheory_Published_FormalAlgebraisation_Morphisms_exists_iso
import Theorems.hex_d2.hex_87.Thm_GlobalTheory_Published_FormalAlgebraisation_Morphisms_hom_ext
import Theorems.hex_07.hex_d9.Thm_GlobalTheory_QuotientDescent_hom_ext
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ef.hex_96.Thm_GlobalTheory_SS_ArcInf_IsChart_hom_ext
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_ee.hex_97.Thm_GlobalTheory_SectionAut_exists_iso
import Theorems.hex_5b.hex_37.Thm_GlobalTheory_SectionsProduct_exists_sec_of_cover
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d6.hex_33.Thm_GlobalTheory_ShFam_Pad_GenId_Bdd_symm
import Theorems.hex_51.hex_0e.Thm_GlobalTheory_ShFam_Pad_GenId_exists_chart_of_maximal
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_symm
import Theorems.hex_21.hex_ff.Thm_GlobalTheory_SpecialAmple_exists_iso
import Theorems.hex_fd.hex_0a.Thm_GlobalTheory_Specialise_LocAt_hom_ext
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_f4.hex_86.Thm_GlobalTheory_TestPts_exists_chart_of_maximal
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_73.hex_55.Thm_GlobalTheory_ThickIso_exists_iso
import Theorems.hex_e0.hex_0f.Thm_GlobalTheory_TopOfFamily_exists_iso
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_09.hex_09.Thm_GlobalTheory_TwistLoc_exists_sec_of_cover
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_c6.hex_de.Thm_GlobalTheory_Twist_exists_sec_of_cover
import Theorems.hex_94.hex_30.Thm_GlobalTheory_Twist_sec_ext_of_cover
import Theorems.hex_09.hex_c9.Thm_GlobalTheory_ZH_ClosedImm_Alone_eq
import Theorems.hex_e3.hex_4d.Thm_GlobalTheory_ZH_FibTorus_OnlyShort_eq
import Theorems.hex_c6.hex_74.Thm_GlobalTheory_ZH_IsoCone_exists_iso
import Theorems.hex_b1.hex_92.Thm_GlobalTheory_ZH_ThetaData_exists_iso
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_98.hex_3e.Thm_GlobalTheory_ZM_SFam_exists_iso
import Theorems.hex_39.hex_d0.Thm_GlobalTheory_ZM_SFam_hom_ext
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_3e.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_TCPf_IsTayF_eq
import Theorems.hex_02.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_eq
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_d4.hex_72.Thm_ReciprocityTheory_L2DbarEstimates_E_comm
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_92.hex_b5.Thm_Reformulated_AutPerF_Acris_hom_ext
import Theorems.hex_2e.hex_d8.Thm_Reformulated_AutPerF_BdR_hom_ext
import Theorems.hex_f9.hex_59.Thm_Reformulated_AutPerF_Bst_hom_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM sec_ext_of_cover exists_sec_of_cover)
open Formalism.MainNotions.DIV.Cons (intO SCF)
open GlobalTheory GlobalTheory.ChainPts GlobalTheory.ChainPts.LatUniq
open GlobalTheory.FieldPtGlue GlobalTheory.ShFam.Pad.Pull
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
  {Z : LocM.Mdl Y i₀}
namespace GlobalTheory.ChainPts.LatUniq
theorem _root_.solution (hp : p.Prime) (hW : (p : ℂ) ∈ W.nonunits) [IsDiscreteValuationRing (Z.i.c.V W)]
    {B : Vert.Model (Z.i.c.V W)} (hN : GlobalTheory.IsNormalScheme B.X) {h : B.X ⟶ Z.X}
    (hopn : ∀ η : B.X, (∀ y : B.X, y ⤳ η → y = η) → h η ∈ Z.opn) {r : ℕ} {x : Fin r → Letter Dw} {d : Bool}
    {P P' : EPres B (𝓞 E)} (hP : IsEqLatPres Z h x d P) (hP' : IsEqLatPres Z h x d P') :
    ∃ (e : P.E ≅ P'.E) (e' : P.E' ≅ P'.E'), P.ψ ≫ e.hom = e'.hom ≫ P'.ψ := by
  obtain ⟨a, ha₀⟩ := GlobalTheory.TestPts.exists_chart_of_maximal h hopn (η := genericPoint B.X) fun y hy =>
    (hy.antisymm ((genericPoint_spec B.X).specializes (Set.mem_univ y))).eq
  have ha : ((h ⁻¹ᵁ (Z.U a).1 : B.X.Opens) : Set B.X).Nonempty := ⟨_, ha₀⟩
  obtain ⟨hr, s, h₁, h₂, h₃⟩ := hP
  obtain ⟨hr', s', h₁', h₂', h₃'⟩ := hP'
  have act {Q : EPres B (𝓞 E)} {U : B.X.Opens} {σ : Γ(Q.E'.V, U)} {c : 𝓞 E} {g : Γ(B.X, U)}
      (k : (Q.E'.ρ c : Q.E'.V ⟶ Q.E'.V).app _ σ = g • σ) :
      (Q.E.ρ c : Q.E.V ⟶ Q.E.V).app _ (Q.ψ.hom.app _ σ) = g • Q.ψ.hom.app _ σ := by
    have k' : (Q.E'.ρ c : Q.E'.V ⟶ Q.E'.V) ≫ Q.ψ.hom = Q.ψ.hom ≫ (Q.E.ρ c : Q.E.V ⟶ Q.E.V) := Q.ψ.comm c
    rw [← Scheme.Modules.Hom.app_smul, ← k]
    exact (congrArg (fun q => Scheme.Modules.Hom.app q U σ) k').symm
  obtain ⟨e', he'⟩ := exists_iso hp hW hN ha (hr ▸ P.vb') (hr' ▸ P'.vb') h₁ h₁' _ (h₃ a) (h₃' a)
  obtain ⟨e, he⟩ := exists_iso hp hW hN ha (hr ▸ P.vb) (hr' ▸ P'.vb) h₂ h₂' _ (fun i c => act (h₃ a i c))
    fun i c => act (h₃' a i c)
  refine ⟨e, e', Action.Hom.ext (hom_ext P'.vb ha (h₁.frame a) fun i => ?_)⟩
  change e.hom.hom.app _ (P.ψ.hom.app _ (s a i)) = P'.ψ.hom.app _ (e'.hom.hom.app _ (s a i))
  rw [he, he']
end GlobalTheory.ChainPts.LatUniq
