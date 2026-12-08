-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.UpChart.upNatTie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T17:07:39.360406+00:00
-- url     : https://prove2.me/submissions/11a87e70-b8b2-4b84-b872-b2cbb8e20f5a

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_8c.hex_93.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtUHInjective
import Definitions.hex_b7.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StepZeroTwistReferenceTupleEqId
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_82.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelFunctionalLevelVectorLaws
import Definitions.hex_ae.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PrimeNotMemOfMemQE
import Definitions.hex_3e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsDefiniteLaws
import Definitions.hex_03.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NarrowJetMoments
import Definitions.hex_1a.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPointOfRationalUnitaryAdelicMul
import Definitions.hex_ea.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CouplingCosetFramesInvariantRationalUnitary
import Definitions.hex_b4.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedInvMulLe
import Definitions.hex_f6.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BcPrVEqOneOfAdAt
import Definitions.hex_cb.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpKeepsChart
import Definitions.hex_29.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNotMemConjMem
import Definitions.hex_83.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DualLOneEqDual
import Definitions.hex_2c.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InvMapMulMapMulCancelComplexEmbedding
import Definitions.hex_88.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepGamMemUJ
import Definitions.hex_08.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CosetInMvUp
import Definitions.hex_1f.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InvSmulMem
import Theorems.hex_44.hex_6b.Thm_GlobalTheory_Mem_Col2_UpChart_deco_up
import Theorems.hex_c0.hex_7f.Thm_GlobalTheory_Mem_Col2_UpChart_locP_congr
import Theorems.hex_d1.hex_51.Thm_GlobalTheory_Mem_Col2_UpChart_mulLat_ufGL
import Theorems.hex_77.hex_87.Thm_GlobalTheory_Mem_Col2_UpChart_f_out
import Theorems.hex_db.hex_7c.Thm_GlobalTheory_Mem_Col2_UpChart_exists_level
import Theorems.hex_78.hex_56.Thm_GlobalTheory_Mem_Col2_UpChart_upAt_spec
import Theorems.hex_d9.hex_56.Thm_GlobalTheory_Mem_Col2_UpChart_isPt_up
import Theorems.hex_3b.hex_e2.Thm_GlobalTheory_Mem_Col2_UpChart_sub_mem
import Theorems.hex_90.hex_9e.Thm_Formalism_ELL_FormalGroupCubeJets_chain
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_68.hex_15.Thm_Formalism_L2_Col_CoordAt_sub_mem
import Theorems.hex_26.hex_89.Thm_Formalism_L2_Col_DecoF_mv_smul
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_99.hex_8d.Thm_Formalism_L2_Col_T_unif
import Theorems.hex_b7.hex_a1.Thm_Formalism_L2_Col_moveHyp_of_ok
import Theorems.hex_aa.hex_74.Thm_Formalism_L2_Col_toGLm_mulVec
import Theorems.hex_7e.hex_5a.Thm_Formalism_L2_DIV_ChainTie_chain
import Theorems.hex_8c.hex_28.Thm_Formalism_L2_DIV_FirstCols_chain
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_59.hex_86.Thm_Formalism_L2_Forms_FormsTied_up
import Theorems.hex_c6.hex_7e.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_up
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_88.hex_29.Thm_Formalism_L2_Th1_A_IsDer_map_natCast
import Theorems.hex_bc.hex_a9.Thm_Formalism_L2_Th1_A_Plus_map_inv
import Theorems.hex_97.hex_3c.Thm_Formalism_L2_Th1_B_Jets_chain
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_e6.hex_14.Thm_Formalism_LT_LTL_stab
import Theorems.hex_86.hex_b0.Thm_Formalism_MainNotions_Lnk_up
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_d1.hex_23.Thm_GlobalTheory_LvT_StartTie_ForgetsFrames_up
import Theorems.hex_59.hex_26.Thm_GlobalTheory_Mem_Col2_DilFv_fv_mk
import Theorems.hex_ff.hex_11.Thm_GlobalTheory_Mem_Col2_TC_ldG_eq_dual_hStd
import Theorems.hex_1a.hex_0e.Thm_GlobalTheory_Mem_Col2_TC_spaces_in_coordinates
import Theorems.hex_bb.hex_54.Thm_GlobalTheory_Mem_Col2_TC_step_gam_mem_UJ
import Theorems.hex_8e.hex_97.Thm_GlobalTheory_Mem_Col2_TC_tr_eq_of_isTr
import Theorems.hex_d4.hex_be.Thm_GlobalTheory_Mem_Col2_TC_up_keeps_chart
import Theorems.hex_25.hex_5e.Thm_GlobalTheory_Mem_Col2_TDat_fv_mk
import Theorems.hex_55.hex_3c.Thm_GlobalTheory_Mem_FieldsLaws_fields_ok
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_03.hex_fd.Thm_GlobalTheory_ThetaMove_Dom_trans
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.UpChart
variable {B : Base} {X : PreX B.toPre} (I : TC B X)
set_option maxHeartbeats 4000000
namespace GlobalTheory.Mem.Col2.UpChart
theorem _root_.solution : ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok → TC.Pins B X → ∀ (l : I.Laws) (Z : TC.Later B (I.cols l)), ∀ (u : B.Word) (a : I.ι) (i : ℕ) (hi : i ≤ B.R.m) (bad : Set (HeightOneSpectrum (𝓞 B.host.F))) (Ch : Type) (chOf : (I.stp u a i).Cl → Ch) (K : ∀ β : Ch, LevelChart (I.rec7 l Z) (B.T u) bad i hi (fun c : {c // chOf c = β} => (I.chain l u a).stab i c.1) (fun c => latCrd (I.rec7 l Z) i hi (I.latAt u a i c.1))) (eY : (I.chain l u a).Y i ≃ Formalism.L2.Forms.Fr (I.rec7 l Z) i hi) (eV : (I.atT l u a).vT ≃ {v : HeightOneSpectrum (𝓞 (I.rec7 l Z).host.F) // (B.T u : 𝓞 (I.rec7 l Z).host.F) ∈ v.asIdeal}) (L : LevelCompatibleLattices (D := (I.rec7 l Z)) (I.fm l u a) (B.T u) (I.resT l u a) i hi fun c => latCrd (I.rec7 l Z) i hi (I.latAt u a i c)), I.ReadsK l Z u a i hi chOf K → I.IdY l Z u a i hi eY → I.IdV l u a eV → I.IdL l Z u a i hi L → UpNatTieG L eY eV K := by
  intro B X I hI hP l Z u a i hi bad Ch chOf K eY eV L hK hY hV hL
  rintro v _ ⟨c, rfl⟩ z hz
  have hch := _root_.GlobalTheory.Mem.Col2.TC.up_keeps_chart I hI hP l Z u a i hi chOf K hK v c _ hz
  obtain ⟨k, hR⟩ := hK
  have hJ := ((spaces_in_coordinates I hI hP l Z).2.2.2 i hi).1
  have hlat := (((spaces_in_coordinates I hI hP l Z).2.2.2 i hi).2.2 u a).1
  have hD : ∀ c, LdG (I.rec7 l Z) i hi (latCrd (I.rec7 l Z) i hi (I.latAt u a i c)) =
      Formalism.HermitianLatticesTheory.dual (hStd B.host.E (B.R.N i)) ((I.stp u a i).rep c).1.1.deco.1.L := fun c =>
    (_root_.GlobalTheory.Mem.Col2.TC.ldG_eq_dual_hStd I hI hP l Z u a i hi _).trans (congrArg _ (hlat c))
  have hy : ∀ β (c : {c // chOf c = β}), ((K β).y c).1 = ((K (chOf c.1)).y ⟨c.1, rfl⟩).1 := by
    rintro _ ⟨c, rfl⟩
    rfl
  have e2 : PvG (D := I.rec7 l Z) (I.resT l u a) v = v.1.asIdeal := Ideal.mk_ker (R := 𝓞 B.fields.E) (I := v.1.asIdeal)
  obtain ⟨δ, hδ, hδ1, hδ2⟩ := isPt_up I hI l u a i hR v c (L.pr v c z) hz
  obtain ⟨κ, hκ1, hκ2⟩ := exists_level I hI l u a i hR v c (L.pr v c z) hz hch δ hδ2 (chOf c) hch
  have hδ' : δ ∈ UPts (sigD (I.rec7 l Z)) (gramN (I.rec7 l Z) i hi) (FiniteAdeleRing (𝓞 (I.rec7 l Z).host.F) (I.rec7 l Z).host.F) := by
    rw [hJ]
    exact hδ
  have hg := (I.stp u a i).mv_smul c.1 (upperParabolic I u a i v c (L.pr v c z))
  have hT := T_unif (FieldsLaws.fields_ok B) l.pr u v
  have hact := (congrArg (fun q : (I.stp u a i).D c.1 => q.1.1.deco.1) hg).trans (upAt_spec I hI l u a i v c (L.pr v c z) hz).1
  obtain ⟨d1, d2, d3⟩ := deco_up (d' := ((I.stp u a i).rep ((I.fm l u a).up i v c (L.pr v c z))).1.1.deco.1)
    ((I.stp u a i).rep c).1.1.deco.2 v (moveHyp_of_ok l.pr u v) hT.1 hT.2 (Quotient.out (L.pr v c z)).2
    (f_out I l u a i v c (L.pr v c z) hz) ((I.stp u a i).mv c.1 (upperParabolic I u a i v c (L.pr v c z))).1.2 hact
    (sub_mem I hI hP l Z u a i hi L hL v c z _ (Quotient.out_eq _))
  refine ⟨hch, ⟨_, _root_.GlobalTheory.Mem.Col2.TC.step_gam_mem_UJ I hI hP l Z u a i hi c.1 ((I.stp u a i).mv c.1 (upperParabolic I u a i v c (L.pr v c z)))⟩, ⟨δ, hδ'⟩, κ⁻¹,
    fun v' hv' => hδ1 v' fun e => hv' (e.trans (hV v).symm), ?_, ?_, ?_, fun x hx => ?_, fun h s s' hs => ?_⟩
  · refine Eq.trans (congrArg (_ * ·) (hy (chOf c) ⟨_, hch⟩)) ?_
    exact eq_mul_inv_of_mul_eq hκ1.symm
  · refine locP_congr (E := B.fields.E) (hJ' := v.1.isPrime) e2 ?_
    refine Eq.trans (congrArg _ ((mulLat_ufGL _ _).trans (congrArg _ (hlat _)))) (d1.trans (congrArg _ (hD c).symm))
  · refine locP_congr (E := B.fields.E) (hJ' := v.1.isPrime) e2 ?_
    refine Eq.trans (congrArg _ ((mulLat_ufGL _ _).trans (congrArg _ (hD _)))) (d2.trans (congrArg _ ?_))
    rw [map_natCast, ← hD c]
    rfl
  · obtain ⟨x₁, h₁⟩ := Submodule.Quotient.mk_surjective _ (L.pr v _ x)
    obtain ⟨x₂, h₂⟩ := Submodule.Quotient.mk_surjective _ (L.pr v c ⟨_, hx⟩)
    have a1 := sub_mem I hI hP l Z u a i hi L hL v _ x x₁ h₁
    have a2 := sub_mem I hI hP l Z u a i hi L hL v c ⟨_, hx⟩ x₂ h₂
    have a3 := d3 x.1 x₁.1 x₂.1 x₁.2 a1 x₂.2 (by
      have e := toGLm_mulVec ((I.stp u a i).mv c.1 (upperParabolic I u a i v c (L.pr v c z))).1.1 x.1
      exact (congrArg (fun t : Sp B.fields.E (B.R.N i) => ((B.T u : ℕ) : 𝓞 B.fields.E) • t - x₂.1 ∈ _) e).mp a2)
    exact ((congrArg _ h₁.symm).trans (DilFv.fv_mk ((I.atIn u a).A i) ((l.lev u a).lev i) v _ x₁)).trans
      (a3.trans ((congrArg _ h₂.symm).trans (DilFv.fv_mk ((I.atIn u a).A i) ((l.lev u a).lev i) v c x₂)).symm)
  · refine (_root_.GlobalTheory.Mem.Col2.TC.tr_eq_of_isTr I hI hP l Z u a i hi eY hY c.1 _ h s s' hs).trans ?_
    have e : ((K (chOf c)).lev.chi κ⁻¹)⁻¹ = (K (chOf c)).lev.chi κ :=
      (congrArg (·⁻¹) (MonoidHom.map_inv (K (chOf c)).lev.chi κ)).trans (inv_inv _)
    exact congrArg (· * h s') (hκ2.symm.trans (congrArg (fun t : ℂˣ => (t : ℂ)) e.symm))
end GlobalTheory.Mem.Col2.UpChart
