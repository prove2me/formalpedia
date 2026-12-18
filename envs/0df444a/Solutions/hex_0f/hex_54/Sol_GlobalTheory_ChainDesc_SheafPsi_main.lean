-- Prove2me | solution 1 for GlobalTheory.ChainDesc.SheafPsi.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T02:48:01.126609+00:00
-- url     : https://prove2.me/submissions/3982b268-29c9-47e1-bf6c-e38970b20357

import Mathlib
import Definitions.hex_75.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrdInjective
import Definitions.hex_d4.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveMapsGlueAffineCoverStatement
import Definitions.hex_fd.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrob
import Definitions.hex_d9.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalChainsGlueCharPFibre
import Theorems.hex_ae.hex_40.Thm_GlobalTheory_ChainDesc_SheafPsi_exists_psi
import Theorems.hex_b5.hex_ea.Thm_GlobalTheory_ChainDesc_SheafPsi_exists_rep
import Theorems.hex_03.hex_c0.Thm_GlobalTheory_ChainDesc_SheafPsi_psi_res
import Theorems.hex_cb.hex_c1.Thm_Formalism_HC_D7_exists_rep
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_e4.hex_dc.Thm_GlobalTheory_CompHt_IsHTFrameCp_mem
import Theorems.hex_f0.hex_44.Thm_GlobalTheory_Cris_Thick_Hom_mem
import Theorems.hex_a2.hex_b8.Thm_GlobalTheory_FamIntAt_exists_psi
import Theorems.hex_8b.hex_7e.Thm_GlobalTheory_FormTies_ProductsShort_mem
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_91.hex_1f.Thm_GlobalTheory_GroupGlue_exists_rep
import Theorems.hex_96.hex_b7.Thm_GlobalTheory_HilbertSamuel_Data_MulStable_mem
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_b9.hex_44.Thm_GlobalTheory_LevelCover_exists_rep
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_6f.hex_60.Thm_GlobalTheory_MatchParts_exists_rep
import Theorems.hex_ab.hex_e2.Thm_GlobalTheory_PerfectPairing_exists_rep
import Theorems.hex_7d.hex_85.Thm_GlobalTheory_PointUnif_IsExp_exists_rep
import Theorems.hex_74.hex_33.Thm_GlobalTheory_Reg_SecGlue_exists_rep
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_d6.hex_33.Thm_GlobalTheory_ShFam_Pad_GenId_Bdd_symm
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_symm
import Theorems.hex_d1.hex_c5.Thm_GlobalTheory_SimLift_exists_rep
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_9f.hex_37.Thm_GlobalTheory_T_additive_maps_glue_affine_cover
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_5a.hex_01.Thm_GlobalTheory_ThetaRational_exists_rep
import Theorems.hex_ba.hex_e3.Thm_GlobalTheory_ThetaSpecialise_exists_psi
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_f7.hex_e8.Thm_GlobalTheory_UU_Weight_exists_rep
import Theorems.hex_0c.hex_50.Thm_GlobalTheory_WeightPoint_exists_rep
import Theorems.hex_06.hex_65.Thm_GlobalTheory_ZH_WeightZeroUnit_exists_rep
import Theorems.hex_f1.hex_e1.Thm_GlobalTheory_ZJ_KerSubgroup_exists_rep
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_f6.hex_2c.Thm_ReciprocityTheory_L2DbarEstimates_C_mv
import Theorems.hex_69.hex_48.Thm_ReciprocityTheory_L2DbarEstimates_mv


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
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.GroupBplus (AffOp)
open GlobalTheory.RingChain (RChain mv baseOf Qt IsFrobLin)
open GlobalTheory.ChainPts.PullHT (pullA)
open GlobalTheory.PerfdLat (piMap)
open scoped TensorProduct Pointwise
open GlobalTheory.ChainPts
open GlobalTheory.ChainDesc
open GlobalTheory GlobalTheory.ChainDesc GlobalTheory.ChainDesc.SheafPsi
namespace GlobalTheory.ChainDesc.SheafPsi
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (p : ℕ) [Fact p.Prime] (B : GlobalTheory.Vert.Model O) (Λ : Type) [CommRing Λ] (h o : ℕ) (Lie Om : AM B Λ) (π : Γ(B.X, ⊤)) (γ : ℕ → Γ(B.X, ⊤)) (M : Λ →+* Matrix (Fin h) (Fin h) ℤ) (E : ℕ → B.X.Modules) (ι : ∀ n, E n ⟶ freeModule B.X (Fin h)) (I : Type) (V : I → B.X.Opens) (D : ∀ i, ChainOn p h o Lie Om π γ (V i)) (hp : (p : Γ((fibI p B).subscheme, ⊤)) = 0), IsLoc M ι V D → ∀ n < o, ∀ (Q Q' : AM B Λ) (t : E n ⟶ Q.V) (t' : E (n + 1) ⟶ Q'.V), IsQuot M (ι n) (baseOn h π) Q t → IsQuot M (ι (n + 1)) (baseOn h π) Q' t' → Nonempty (Q ≅ frobA p hp Q') := by
  intro O _ _ _ p _ B Λ _ h o Lie Om π γ M E ι I V D hp hL n hn Q Q' t t' k k'
  obtain ⟨hV, hc, hVV, hE, hF, hO, hA⟩ := hL
  haveI := (hE n).2
  haveI := (hE (n + 1)).2
  haveI := k.1
  haveI := k'.1
  choose ψ hψ1 hψ2 using fun i => exists_psi hn k k' (hV i) (D i) (hF i)
  obtain ⟨e⟩ := GlobalTheory.T.additive_maps_glue_affine_cover O p B Λ hp Q' Q I V 0 ψ hV hc hVV hψ1 (fun i i' => by
      obtain ⟨D', hD', r1, r2⟩ := hO i i'
      obtain ⟨χ, hχ1, hχ2⟩ := exists_psi hn k k' (hVV i i') D' hD'
      exact ⟨χ, hχ1, psi_res hn k' (hV i) _ (D i) (hF i) D' r1 _ _ (hψ2 i) hχ2,
        psi_res hn k' (hV i') _ (D i') (hF i') D' r2 _ _ (hψ2 i') hχ2⟩) (fun i a u => by
      obtain ⟨s', s, x', x, hx', hx, e, rfl⟩ := exists_rep hn k' (hV i) (D i) (hF i) u
      have m' := (hA i a).mem _ _ x'.2
      have m := (hA i a).mem _ _ x.2
      obtain ⟨z', hz'⟩ : mv (RingHom.id _) (M a) x'.1 ∈ latOf (ι (n + 1)) (V i) := hF i (n + 1) hn ▸ m'
      obtain ⟨z, hz⟩ : mv (RingHom.id _) (M a) x.1 ∈ latOf (ι n) (V i) := hF i n hn.le ▸ m
      rw [hψ2 i s' s x' x hx' hx e, (k'.2 _ (hV i)).2.2 a s' z' (by rw [hz', hx']),
        (k.2 _ (hV i)).2.2 a s z (by rw [hz, hx])]
      exact hψ2 i z' z ⟨_, m'⟩ ⟨_, m⟩ hz'.symm hz.symm ((hA i a).ψ n hn x' _ x _ rfl rfl e))
  exact ⟨e.symm⟩
end GlobalTheory.ChainDesc.SheafPsi
