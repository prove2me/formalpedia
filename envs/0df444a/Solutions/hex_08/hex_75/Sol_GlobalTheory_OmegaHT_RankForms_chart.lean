-- Prove2me | solution 1 for GlobalTheory.OmegaHT.RankForms.chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T23:36:59.78957+00:00
-- url     : https://prove2.me/submissions/dd85b05d-d403-4039-9f4a-9dfddef383e3

import Mathlib
import Definitions.hex_b1.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutsSecOfIsLat
import Definitions.hex_e4.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalModelNonvanishingWeights
import Definitions.hex_bc.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaBasisStatement
import Theorems.hex_ca.hex_87.Thm_GlobalTheory_OmegaHT_RankForms_map_rowMinor
import Theorems.hex_30.hex_10.Thm_GlobalTheory_OmegaHT_RankForms_exists_comb_of_dvd
import Theorems.hex_0c.hex_4a.Thm_GlobalTheory_OmegaHT_RankForms_isTanBasis_map
import Theorems.hex_2f.hex_08.Thm_GlobalTheory_OmegaHT_RankForms_spansP_map
import Theorems.hex_b1.hex_83.Thm_GlobalTheory_OmegaHT_RankForms_cutsHT_map
import Theorems.hex_32.hex_2b.Thm_GlobalTheory_OmegaHT_RankForms_spansP_rows
import Theorems.hex_b2.hex_38.Thm_GlobalTheory_OmegaHT_RankForms_cutsHT_rows
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_16.hex_a5.Thm_GlobalTheory_Adelic_projSys_gen_mem
import Theorems.hex_71.hex_16.Thm_GlobalTheory_CorankOne_fnMap_fnOf_appLE
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_d7.hex_5d.Thm_GlobalTheory_InvertIdeal_exists_common_open
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_03.hex_23.Thm_GlobalTheory_PolFan_IsCone_injective
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_d6.hex_33.Thm_GlobalTheory_ShFam_Pad_GenId_Bdd_symm
import Theorems.hex_c2.hex_25.Thm_GlobalTheory_ShFam_Pad_HTBound_Rep_map_mul
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_0d.hex_b0.Thm_GlobalTheory_ZJ_TestNorm_gen_mem
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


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
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison GlobalTheory.ChainPts
open GlobalTheory.LineNorm (IsTanBasis)
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO SCF)
open GlobalTheory.OmegaHT
open GlobalTheory GlobalTheory.OmegaHT GlobalTheory.OmegaHT.RankForms
open GlobalTheory.Cartier GlobalTheory.VB
open GlobalTheory.TrueGeo.SmallSec (fnMap)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {X : Scheme.{0}}
  (t : SAB H X) (p : ℕ)
namespace GlobalTheory.OmegaHT.RankForms
theorem _root_.solution {S S' : Scheme.{0}} [IsIntegral S] [IsIntegral S'] (φ : S' ⟶ S) (ρ : S ⟶ X)
    (hη : φ (genericPoint S') ⤳ genericPoint S) (V : S.affineOpens) (hV : genericPoint S ∈ V.1) {g n : ℕ}
    {e : Fin g → (Sp (DualNumber Γ(S, V.1)) ⟶ t.G.left)} {η : Fin n → Fin g → Γ(S, V.1)}
    (he : IsTanBasis t (R := Γ(S, V.1)) (V.2.fromSpec ≫ ρ) e) (hs : SpansP p η)
    (hc : CutsHT t p (A := Γ(S, V.1)) (V.2.fromSpec ≫ ρ) e η) (J : Fin g → Fin n) (y : S') (hy : y ∈ φ ⁻¹ᵁ V.1)
    (hJ : fnOf V.1 hV (rowMinor η J) ≠ 0)
    (hdiv : ∀ K : Fin g → Fin n, ∃ u, RegAt y u ∧
      u * fnMap φ hη (fnOf V.1 hV (rowMinor η J)) = fnMap φ hη (fnOf V.1 hV (rowMinor η K))) :
    ∃ (V' : S'.affineOpens) (g : ℕ) (e : Fin g → (Sp (DualNumber Γ(S', V'.1)) ⟶ t.G.left))
      (η : Fin g → Fin g → Γ(S', V'.1)), y ∈ V'.1 ∧ IsTanBasis t (R := Γ(S', V'.1)) (V'.2.fromSpec ≫ φ ≫ ρ) e ∧
        SpansP p η ∧ CutsHT t p (A := Γ(S', V'.1)) (V'.2.fromSpec ≫ φ ≫ ρ) e η := by
  classical
  choose u hu huJ using hdiv
  obtain ⟨W, hyW, hW⟩ := InvertIdeal.exists_common_open (x := y) hu
  choose s hsu using hW
  obtain ⟨U, hU, hyU, hUle⟩ := exists_isAffineOpen_mem_and_subset (X := S') (x := y) (U := W ⊓ φ ⁻¹ᵁ V.1) ⟨hyW, hy⟩
  have hle : U ≤ φ ⁻¹ᵁ V.1 := fun z hz => (hUle hz).2
  have hle' : U ≤ W := fun z hz => (hUle hz).1
  have hgU : genericPoint S' ∈ U := gen_mem hyU
  have : Nonempty U := ⟨⟨y, hyU⟩⟩
  let ψ : Γ(S, V.1) →+* Γ(S', U) := (φ.appLE V.1 U hle).hom
  have hx : hU.fromSpec ≫ φ ≫ ρ = spMap ψ ≫ V.2.fromSpec ≫ ρ := by
    rw [← Category.assoc, ← IsAffineOpen.SpecMap_appLE_fromSpec φ V.2 hU hle, Category.assoc]
    rfl
  have hfn (K : Fin g → Fin n) : fnOf U hgU (rowMinor (fun j i => ψ (η j i)) K) =
      fnMap φ hη (fnOf V.1 hV (rowMinor η K)) := by
    rw [CorankOne.fnMap_fnOf_appLE φ hη hle hV hgU, ← map_rowMinor]
  have hN := exists_comb_of_dvd (η := fun j i => ψ (η j i)) (J := J) (fun h0 => by
    have e := hfn J
    rw [h0, map_zero] at e
    exact hJ ((map_eq_zero_iff _ (fnMap φ hη).injective).1 e.symm)) fun K =>
      ⟨resG S' hle' (s K), fnOf_injective _ hgU (by rw [map_mul, hfn, hfn, fnOf_resG, hsu, mul_comm, huJ])⟩
  refine ⟨⟨U, hU⟩, g, fun i => spMap (dualMap ψ) ≫ e i, fun l i => ψ (η (J l) i), hyU, ?_,
    spansP_rows p (spansP_map p hs ψ) hN, ?_⟩
  · exact hx ▸ isTanBasis_map t he ψ
  · exact hx ▸ cutsHT_rows t p (cutsHT_map t p hc ψ) hN
end GlobalTheory.OmegaHT.RankForms
