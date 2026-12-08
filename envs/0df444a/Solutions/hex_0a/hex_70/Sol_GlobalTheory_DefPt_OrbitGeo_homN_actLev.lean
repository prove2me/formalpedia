-- Prove2me | solution 1 for GlobalTheory.DefPt.OrbitGeo.homN_actLev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T01:20:45.330876+00:00
-- url     : https://prove2.me/submissions/755d6491-34c8-4e43-8dfc-8b5abd1ed7bc

import Mathlib
import Definitions.hex_f4.hex_31.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EigLatLe
import Definitions.hex_ca.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftLaSpec
import Definitions.hex_af.hex_a4.Def_Formalism_LocalToGlobal_ProjectiveLattices_SpMapAlgHomId
import Definitions.hex_65.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeOrbitProjectorEigen
import Definitions.hex_22.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ISupIndepRangeInc
import Definitions.hex_0a.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCuspOnRestrict
import Definitions.hex_fb.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelActionPreservesIntegralCuspForms
import Definitions.hex_b7.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemSuppOnIffIdemMulOfNatural
import Definitions.hex_16.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenImmersionOfSection
import Definitions.hex_13.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniqueFramedPointMoveUniversalTriple
import Definitions.hex_8e.hex_89.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevelActionMemCuspForms
import Definitions.hex_91.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelMoveEigenlatticeSlopeDefinite
import Theorems.hex_f7.hex_f6.Thm_GlobalTheory_DefPt_OrbitGeo_liesOn_congr
import Theorems.hex_8c.hex_2f.Thm_Formalism_L2_Pj_pnorm_eq_of_unit
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_fe.hex_c7.Thm_Formalism_TwoAdicCyclotomicDecomposition_v4
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_05.hex_bb.Thm_GlobalTheory_AbPartSym_exists_move
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_38.hex_03.Thm_GlobalTheory_AllWt_modelWt_wtZ
import Theorems.hex_bc.hex_34.Thm_GlobalTheory_ArcDataDescent_exists_match
import Theorems.hex_5f.hex_a8.Thm_GlobalTheory_CharAgree_exists_match
import Theorems.hex_b1.hex_e1.Thm_GlobalTheory_ChartBaseChange_exists_move
import Theorems.hex_08.hex_8e.Thm_GlobalTheory_Ex_AbPartCube_exists_move
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_9a.hex_cc.Thm_GlobalTheory_FamIntAt_exists_move
import Theorems.hex_98.hex_9b.Thm_GlobalTheory_FamRep_IsTM_congr
import Theorems.hex_fe.hex_6b.Thm_GlobalTheory_FieldBaseChange_exists_move
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_28.hex_24.Thm_GlobalTheory_FrameMove_exists_move
import Theorems.hex_3b.hex_e6.Thm_GlobalTheory_FrameNorm_exists_unitFr_frBor
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_4f.hex_c7.Thm_GlobalTheory_Frames_algebraic_laws
import Theorems.hex_a9.hex_1d.Thm_GlobalTheory_GeneratorFunctor_Pt_congr
import Theorems.hex_5e.hex_a3.Thm_GlobalTheory_GeneratorLaw_Rep_congr
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_0c.hex_1b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LevelPairAction_LevAct_congr
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_92.hex_eb.Thm_GlobalTheory_LevCover_ClopenCond_congr
import Theorems.hex_04.hex_70.Thm_GlobalTheory_LevelActionLaws_exists_move
import Theorems.hex_dd.hex_ab.Thm_GlobalTheory_LevelCusp_exists_match
import Theorems.hex_ca.hex_d8.Thm_GlobalTheory_ModelData_LabelMatch_exists_match
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_03.hex_22.Thm_GlobalTheory_PrimeUnif_exists_move
import Theorems.hex_a5.hex_aa.Thm_GlobalTheory_RelExp_HolAt_congr
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_08.hex_5a.Thm_GlobalTheory_RigidGeneric_exists_move
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_1c.hex_ca.Thm_GlobalTheory_SS_FinUnion_exists_move
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_11.hex_ca.Thm_GlobalTheory_ThetaCompare_Reg_congr
import Theorems.hex_25.hex_fa.Thm_GlobalTheory_TorsFrameInt_exists_move
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_a7.hex_ad.Thm_GlobalTheory_TwistZero_Triv_congr
import Theorems.hex_21.hex_88.Thm_GlobalTheory_UT_CoefField_HE_congr
import Theorems.hex_92.hex_2d.Thm_GlobalTheory_UT_CoefVal_HV_congr
import Theorems.hex_d8.hex_30.Thm_GlobalTheory_UT_SymFrame_GRep_congr
import Theorems.hex_71.hex_08.Thm_GlobalTheory_UU_BoxSec_Rep_congr
import Theorems.hex_4e.hex_33.Thm_GlobalTheory_UU_ToChart_exists_match
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_10.hex_32.Thm_GlobalTheory_ZH_TwSec_Cob_congr
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_9e.hex_5e.Thm_GlobalTheory_lawsFieldsSeparately
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_3b.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_v4
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DefPt GlobalTheory.DefPt.OrbitGeo
open CategoryTheory NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.Pj GlobalTheory.DualWeyl GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.DefPt ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open scoped Matrix Classical
variable {D : D7} {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}
  {G : Type} [Group G] {lev : G → (Dw.La →ₗ[𝓞 D.host.E] Dw.La) × (Dw.La →ₗ[𝓞 D.host.E] Dw.La)}
variable {r : ℕ} {U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r} {ξ : ℝ} {a : (D.host.E →+* ℂ) × ℕ → ℕ} {n : ℕ}
namespace GlobalTheory.DefPt.OrbitGeo
theorem _root_.solution (hC : DefCase U ξ) (hL : ActLev (Xo := Xo) c lev) (hD : Dom a n) (g : G) {Z Z' : Comp Xo c}
    (h : ∀ (S : Type) [CommRing S] [Algebra c.F S] (y y' : FrPt Xo c S), levR (lev g) y y' →
      (LiesOn Z y' ↔ LiesOn Z' y)) {σ : c.F →+* ℂ} (hσ : GoodEmb c σ) {f : Rul Xo c} (hf : f ∈ sec Xo c a n)
    {z : Σ k, Frame ((U σ).X k).Ψ r} (hz : z ∈ framesOn (U σ) Z') :
    ∃ z' ∈ framesOn (U σ) Z, homN (U σ) ξ (wtZ a n) (actLev c lev g f) z = homN (U σ) ξ (wtZ a n) f z' := by
  obtain ⟨k, x⟩ := z
  obtain ⟨hx, hZ⟩ := hz
  have hU := hC.unf σ hσ
  have hpq : 1 ≤ Dw.p + Dw.q := hC.p.trans (Nat.le_add_right _ _)
  obtain ⟨hun1, hun2⟩ := GlobalTheory.FrameNorm.exists_unitFr_frBor _ H Dw l Xo c σ r (Formalism.L2.PjFree.Unf.ofPj (U σ)) hσ hU
  obtain ⟨x₀, hx₀, -, ⟨t₀, ht₀⟩, hn₀⟩ := hun1 k ⟨x, hx⟩
  obtain ⟨y', hy', hv⟩ := exists_move hL g ((U σ).un k x₀)
  obtain ⟨k', x', t, hx', hb⟩ := hun2 y'
  have hZ' : LiesOn Z ((U σ).un k' x') :=
    liesOn_congr hb.1.symm ((h _ _ _ hy').2 (liesOn_congr ht₀.1.symm hZ))
  obtain ⟨ρ, ν, -, -, hm⟩ := hy'
  obtain ⟨-, -, -, -, -, -, ht⟩ := GlobalTheory.LevelCusp.exists_match (U := Formalism.L2.PjFree.Unf.ofPj (U σ)) hσ hU (hU.1 ▸ hpq)
    (fun k k' τ => (hC.xi σ hσ k τ).trans (hC.xi σ hσ k' τ).symm) hm hb hx₀ hx'
  refine ⟨⟨k', x'.1⟩, ⟨x'.2, hZ'⟩, ?_⟩
  have hsec := hU.2.2.2.2.1 a n hD _ (actLev_mem_sec hL g hf) k
  have v1 : rdU (U σ) (actLev c lev g f) k x₀.1 = toC (evR Xo c (actLev c lev g f) ((U σ).un k x₀)) := dif_pos x₀.2
  have v2 : rdU (U σ) f k' x'.1 = toC (evR Xo c f ((U σ).un k' x')) := dif_pos x'.2
  have v3 := (GlobalTheory.Frames.algebraic_laws GlobalTheory.lawsFieldsSeparately.2.1 _ H Dw l Xo c).2.2.2.2.2.2 (CAt σ)
    (inferInstanceAs (IsReduced ℂ)) a n f hf t _ y' hb
  have v4 : ‖toC (wchar (ex Dw a n) t : CAt σ)‖ = 1 := by
    have : toC (wchar (ex Dw a n) t : CAt σ) = ∏ j, toC (t j : CAt σ) ^ ex Dw a n j := rfl
    rw [this, norm_prod]
    exact Finset.prod_eq_one fun j _ => by
      rw [norm_pow, show ‖toC (t j : CAt σ)‖ = 1 from ht j, one_pow]
  have v5 : ‖rdU (U σ) (actLev c lev g f) k x₀.1‖ = ‖rdU (U σ) f k' x'.1‖ := by
    rw [v1, v2, hv f hf.1, v3]
    exact (norm_mul (toC (wchar (ex Dw a n) t : CAt σ)) _).trans (by rw [v4, one_mul]; rfl)
  unfold homN ptN
  rw [modelWt_wtZ]
  congr 1
  exact (hn₀ _ _ hsec).trans (v5.trans (pnorm_eq_of_unit _ _ _ _ hx').symm)
end GlobalTheory.DefPt.OrbitGeo
