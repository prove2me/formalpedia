-- Prove2me | solution 1 for GlobalTheory.PrincipalHartogs.mem_stalkId_of_forall_ringKrullDim_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T10:49:16.555524+00:00
-- url     : https://prove2.me/submissions/fe230ada-d19d-478b-b307-28aac0dec57e

import Mathlib
import Definitions.hex_2b.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InRealConeSelf
import Definitions.hex_c3.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsZeroOfInvOfNotRegularNormal
import Definitions.hex_10.hex_bd.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_DivSheafA
import Definitions.hex_95.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemStalkIdealOfCodimOne
import Theorems.hex_92.hex_6c.Thm_GlobalTheory_PrincipalHartogs_mem_span_singleton_of_forall_height_le_one
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_a5.hex_38.Thm_GlobalTheory_MulCocycle_mem_map_algebraMap_iff
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_03.hex_23.Thm_GlobalTheory_PolFan_IsCone_injective
import Theorems.hex_9a.hex_d8.Thm_GlobalTheory_PrimSec_exists_of_eq
import Theorems.hex_6b.hex_9b.Thm_GlobalTheory_PrimeSection_germ_res
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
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
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_f5.hex_4a.Thm_ReciprocityTheory_AnForm_R_ds_stalkId_eq_map
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
open GlobalTheory GlobalTheory.PrincipalHartogs
namespace GlobalTheory.PrincipalHartogs
theorem _root_.solution : ∀ (V : Scheme.{0}) (I : V.IdealSheafData), (∀ v : V, IsDomain (V.presheaf.stalk v) ∧ IsIntegrallyClosed (V.presheaf.stalk v) ∧ IsNoetherianRing (V.presheaf.stalk v)) → (∀ v : V, (FinalTheorems.stalkId I v).IsPrincipal) → ∀ s : Γ(V, ⊤), (∀ v : V, ringKrullDim (V.presheaf.stalk v) ≤ 1 → (V.presheaf.germ ⊤ v trivial).hom s ∈ FinalTheorems.stalkId I v) → ∀ v : V, (V.presheaf.germ ⊤ v trivial).hom s ∈ FinalTheorems.stalkId I v := by
  intro V I hB hPr s hs v
  obtain ⟨hd, hic, hn⟩ := hB v
  obtain ⟨f, hf0⟩ := (hPr v).principal
  have hf : FinalTheorems.stalkId I v = Ideal.span {f} := hf0
  obtain ⟨U, hU, hv, -⟩ := exists_isAffineOpen_mem_and_subset (x := v) (U := ⊤) trivial
  letI : Algebra Γ(V, U) (V.presheaf.stalk v) := V.presheaf.algebra_section_stalk ⟨v, hv⟩
  haveI hlocv := hU.isLocalization_stalk ⟨v, hv⟩
  set t : Γ(V, U) := V.presheaf.map (homOfLE le_top).op s with ht
  have hgerm : ∀ (y : V) (hy : y ∈ U), (V.presheaf.germ ⊤ y trivial).hom s =
      (V.presheaf.germ U y hy).hom t := fun y hy => by
    rw [ht, ← CommRingCat.comp_apply, V.presheaf.germ_res]
  have key : ∀ q : Ideal (V.presheaf.stalk v), q.IsPrime → q.height ≤ 1 →
      ∃ u, u ∉ q ∧ u * (V.presheaf.germ ⊤ v trivial).hom s ∈ Ideal.span {f} := by
    intro q hq hq1
    let P : Ideal Γ(V, U) := q.comap (algebraMap Γ(V, U) (V.presheaf.stalk v))
    haveI hPp : P.IsPrime := Ideal.comap_isPrime _ q
    let Pt : PrimeSpectrum Γ(V, U) := ⟨P, hPp⟩
    have hyU : hU.fromSpec Pt ∈ U := by
      have : hU.fromSpec Pt ∈ Set.range hU.fromSpec := ⟨Pt, rfl⟩
      rwa [hU.range_fromSpec] at this
    let yU : U := ⟨hU.fromSpec Pt, hyU⟩
    have hPt : hU.primeIdealOf yU = Pt :=
      hU.fromSpec.isOpenEmbedding.injective (hU.fromSpec_primeIdealOf yU)
    letI : Algebra Γ(V, U) (V.presheaf.stalk yU.1) := V.presheaf.algebra_section_stalk yU
    have hlocy := hU.isLocalization_stalk yU
    rw [hPt] at hlocy
    have hdim : ringKrullDim (V.presheaf.stalk yU.1) ≤ 1 := by
      rw [IsLocalization.AtPrime.ringKrullDim_eq_height P (V.presheaf.stalk yU.1)]
      have := IsLocalization.height_comap (hU.primeIdealOf ⟨v, hv⟩).asIdeal.primeCompl q
      change (P.height : WithBot ℕ∞) ≤ 1
      rw [show P = Ideal.under Γ(V, U) q from rfl, this]
      exact_mod_cast hq1
    have hy := hs yU.1 hdim
    rw [hgerm yU.1 hyU, ds_stalkId_eq_map I ⟨U, hU⟩ yU.1 hyU] at hy
    change algebraMap Γ(V, U) (V.presheaf.stalk yU.1) t ∈
      Ideal.map (algebraMap Γ(V, U) (V.presheaf.stalk yU.1)) (I.ideal ⟨U, hU⟩) at hy
    obtain ⟨⟨a, w⟩, e⟩ := (IsLocalization.mem_map_algebraMap_iff P.primeCompl _).mp hy
    rw [← map_mul] at e
    obtain ⟨c, hc⟩ := IsLocalization.exists_of_eq (M := P.primeCompl) e
    refine ⟨algebraMap Γ(V, U) (V.presheaf.stalk v) (c * w), ?_, ?_⟩
    · exact (P.primeCompl.mul_mem c.2 w.2 : (c : Γ(V, U)) * w ∉ P)
    · rw [← hf, ds_stalkId_eq_map I ⟨U, hU⟩ v hv, hgerm v hv]
      change algebraMap Γ(V, U) (V.presheaf.stalk v) (c * w) * algebraMap Γ(V, U) _ t ∈
        Ideal.map (algebraMap Γ(V, U) (V.presheaf.stalk v)) (I.ideal ⟨U, hU⟩)
      rw [← map_mul, show (c : Γ(V, U)) * w * t = c * (t * w) by ring, hc]
      exact Ideal.mem_map_of_mem _ (Ideal.mul_mem_left _ _ a.2)
  rw [hf]
  exact mem_span_singleton_of_forall_height_le_one f _ key
end GlobalTheory.PrincipalHartogs
