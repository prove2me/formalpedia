-- Prove2me | solution 1 for GlobalTheory.UPoinc.finite_types_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-17T23:59:15.623488+00:00
-- url     : https://prove2.me/submissions/a7a22521-dfce-47f7-a4da-9934a8e560a4

import Mathlib
import Definitions.hex_8f.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SpecializesGenericImage
import Definitions.hex_ad.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsMonoFamNontrivial
import Definitions.hex_43.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinitelyManyIsoClassesProjectiveNumberField
import Definitions.hex_79.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingOfIntegersProjectiveModuleIntFinrank
import Definitions.hex_d4.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinFormSymmBilinEqSumLiftsOddStatement
import Definitions.hex_03.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteConesPolarizedFanLevelStructureStatement
import Definitions.hex_f6.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInvFunEqMinIntLinearFormsOnConesStatement
import Definitions.hex_38.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteMinimiserSystemsBalancedFormsUptoAutStatement
import Definitions.hex_e2.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportClassMinimisersAlongLinearEquivStatement
import Definitions.hex_55.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeastIntCombinationMinimiserCellUnitary
import Theorems.hex_41.hex_4c.Thm_GlobalTheory_UPoinc_FinTypes_P1
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_d7.hex_42.Thm_GlobalTheory_AddLaw_Represents_equiv
import Theorems.hex_34.hex_af.Thm_GlobalTheory_AddLaw_Represents_of_equiv
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_21.hex_df.Thm_GlobalTheory_ArcTransport_IsTransport_equiv
import Theorems.hex_b6.hex_dc.Thm_GlobalTheory_CompanionTheory_Ar_Fan_CMOrd_of_equiv
import Theorems.hex_44.hex_24.Thm_GlobalTheory_CoverGlue_mem_range
import Theorems.hex_c6.hex_82.Thm_GlobalTheory_FinEt_IsSplitOfRank_finrank_eq
import Theorems.hex_fc.hex_77.Thm_GlobalTheory_Forms_SymSq_finrank_eq
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_6d.hex_25.Thm_GlobalTheory_HermTools_IsExtension_finrank_eq
import Theorems.hex_6c.hex_c2.Thm_GlobalTheory_IsLatticeEmb_finrank_eq
import Theorems.hex_49.hex_69.Thm_GlobalTheory_IsSymplecticBasisOfType_finrank_eq
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_4a.hex_e9.Thm_GlobalTheory_MatchRigid_IsTransport_equiv
import Theorems.hex_cb.hex_59.Thm_GlobalTheory_MulSplit_IsG_equiv
import Theorems.hex_4f.hex_b6.Thm_GlobalTheory_PolFan_CarDim_Tw_TwEval_evalZ
import Theorems.hex_af.hex_65.Thm_GlobalTheory_PolFan_IsPolFanOn_of_equiv
import Theorems.hex_b7.hex_a5.Thm_GlobalTheory_PolFan_Subordinate_trans
import Theorems.hex_1c.hex_f0.Thm_GlobalTheory_ProjModFinIso_finitely_many_iso_classes
import Theorems.hex_89.hex_83.Thm_GlobalTheory_Published_ComplexMultiplicationJSt_finrank_eq
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_e4.hex_7a.Thm_GlobalTheory_ShortVectors_finrank_eq
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_25.hex_ee.Thm_GlobalTheory_TauTwist_QkRel_equiv
import Theorems.hex_2a.hex_07.Thm_GlobalTheory_TorsorUnit_IsTorsorOn_of_equiv
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_e6.hex_00.Thm_GlobalTheory_ZJ_Core_Test_cl
import Theorems.hex_9e.hex_65.Thm_GlobalTheory_ZV_MapDeg_finrank_eq
import Theorems.hex_2a.hex_fd.Thm_GlobalTheory_finite_projective_int_of_ringOfIntegers
import Theorems.hex_6b.hex_88.Thm_ReciprocityTheory_AnForm_R_WData_image
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc
open GlobalTheory
open Classical
namespace GlobalTheory.UPoinc
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (q : ℕ) (φ : InvFun (𝓞 E)), IsPolFan H.bar q φ → ∀ (N : ℕ) [NeZero N], 3 ≤ N → Odd N → ∃ (B ι : ℕ) (𝓛 : ∀ n : ℕ, Finset (Finset ((Fin n → ZMod N) → ℤ))), 1 ≤ ι ∧ ∀ (n : ℕ) (X : Type) [AddCommGroup X] [Module (𝓞 E) X] [Module.Finite (𝓞 E) X] [Module.Projective (𝓞 E) X], Module.finrank (𝓞 E) X ≤ q → ∀ (eb : X ≃ₗ[ℤ] (Fin n → ℤ)), n < B ∧ ∀ (b : LinearMap.BilinForm ℤ X), b ∈ balForms H.bar X → (∀ y, y ≠ 0 → 0 < b y y) → ∀ μ : (Fin n → ZMod N) → X, (∀ cl i, ((eb (μ cl) i : ℤ) : ZMod N) = cl i) → (∀ cl (α : X), (∀ i, ((eb α i : ℤ) : ZMod N) = cl i) → b (μ cl) (μ cl) ≤ b α α) → ∃ L ∈ 𝓛 n, ∀ b' : LinearMap.BilinForm ℤ X, b' ∈ balForms H.bar X → (∀ y, 0 ≤ b' y y) → (∀ cl (α : X), (∀ i, ((eb α i : ℤ) : ZMod N) = cl i) → b' (μ cl) (μ cl) ≤ b' α α) → (∀ ν ∈ L, (ι : ℝ) * φ.evalZ b' ≤ ∑ cl, (ν cl : ℝ) * b' (μ cl) (μ cl)) ∧ ∃ ν ∈ L, (ι : ℝ) * φ.evalZ b' = ∑ cl, (ν cl : ℝ) * b' (μ cl) (μ cl) := by
  intro E _ _ _ H q φ hφ N _ hN3 hNo
  classical
  obtain ⟨R, Y, hY⟩ := GlobalTheory.ProjModFinIso.finitely_many_iso_classes E q
  set B : ℕ := Module.finrank ℚ E * q + 1 with hB
  have hP : ∀ (n : ℕ) (k : Fin R), ∃ (ι : ℕ) (𝓛₀ : Finset (Finset ((Fin n → ZMod N) → ℤ))), 1 ≤ ι ∧
      ((Module.Finite (𝓞 E) (Y k) ∧ Module.Projective (𝓞 E) (Y k) ∧ Module.finrank (𝓞 E) (Y k) ≤ q ∧
        Nonempty (Y k ≃ₗ[ℤ] (Fin n → ℤ))) →
      ∀ (X : Type) [AddCommGroup X] [Module (𝓞 E) X] [Module.Finite (𝓞 E) X] (ebX : X ≃ₗ[ℤ] (Fin n → ℤ))
        (f : X ≃ₗ[𝓞 E] Y k), ∀ b ∈ balForms H.bar X, (∀ x, x ≠ 0 → 0 < b x x) → ∀ μ : (Fin n → ZMod N) → X,
        (∀ cl i, ((ebX (μ cl) i : ℤ) : ZMod N) = cl i) →
        (∀ cl (α : X), (∀ i, ((ebX α i : ℤ) : ZMod N) = cl i) → b (μ cl) (μ cl) ≤ b α α) →
        ∃ L ∈ 𝓛₀, ∀ b' ∈ balForms H.bar X, (∀ x, 0 ≤ b' x x) →
          (∀ cl (α : X), (∀ i, ((ebX α i : ℤ) : ZMod N) = cl i) → b' (μ cl) (μ cl) ≤ b' α α) →
          (∀ ν ∈ L, (ι : ℝ) * φ.evalZ b' ≤ ∑ cl, (ν cl : ℝ) * b' (μ cl) (μ cl)) ∧
            ∃ ν ∈ L, (ι : ℝ) * φ.evalZ b' = ∑ cl, (ν cl : ℝ) * b' (μ cl) (μ cl)) := by
    intro n k
    by_cases hC : Module.Finite (𝓞 E) (Y k) ∧ Module.Projective (𝓞 E) (Y k) ∧ Module.finrank (𝓞 E) (Y k) ≤ q ∧
        Nonempty (Y k ≃ₗ[ℤ] (Fin n → ℤ))
    · obtain ⟨h1, h2, h3, ⟨ebY⟩⟩ := hC
      obtain ⟨ι, 𝓛₀, hι, h⟩ := GlobalTheory.UPoinc.FinTypes.P1 (𝓞 E) H.bar φ (Y k) (hφ (Y k) h3) n N hN3 hNo ebY
      exact ⟨ι, 𝓛₀, hι, fun _ => h⟩
    · exact ⟨1, ∅, le_rfl, fun h => (hC h).elim⟩
  choose ιf 𝓛f hιf h𝓛f using hP
  set ι : ℕ := ∏ n ∈ Finset.range B, ∏ k, ιf n k with hιdef
  have hιpos : 0 < ι := Finset.prod_pos fun n _ => Finset.prod_pos fun k _ => hιf n k
  refine ⟨B, ι, fun n => Finset.univ.biUnion fun k =>
    (𝓛f n k).image fun L => L.image fun ν c => ((ι / ιf n k : ℕ) : ℤ) * ν c, hιpos, ?_⟩
  intro n X _ _ _ _ hXq eb
  obtain ⟨hfinZ, -, hrk⟩ := GlobalTheory.finite_projective_int_of_ringOfIntegers E X
  have hn : Module.finrank ℤ X = n := by rw [eb.finrank_eq, Module.finrank_fin_fun]
  have hnB : n < B := by
    rw [hB, ← hn, hrk]
    have := Nat.mul_le_mul_left (Module.finrank ℚ E) hXq
    omega
  refine ⟨hnB, ?_⟩
  intro b hb hbp μ hμ hmin
  obtain ⟨k, ⟨f⟩⟩ := hY X hXq
  haveI h1 : Module.Finite (𝓞 E) (Y k) := Module.Finite.equiv f
  haveI h2 : Module.Projective (𝓞 E) (Y k) := Module.Projective.of_equiv f
  have h3 : Module.finrank (𝓞 E) (Y k) ≤ q := f.finrank_eq ▸ hXq
  have h4 : Nonempty (Y k ≃ₗ[ℤ] (Fin n → ℤ)) := ⟨f.symm.toAddEquiv.toIntLinearEquiv.trans eb⟩
  obtain ⟨L, hL, hLb⟩ := h𝓛f n k ⟨h1, h2, h3, h4⟩ X eb f b hb hbp μ hμ hmin
  have hdvd : ιf n k ∣ ι := by
    have h5 : ∏ k, ιf n k ∣ ι := Finset.dvd_prod_of_mem (fun n => ∏ k, ιf n k) (Finset.mem_range.2 hnB)
    exact (Finset.dvd_prod_of_mem (fun k => ιf n k) (Finset.mem_univ k)).trans h5
  set c : ℕ := ι / ιf n k with hc
  have hcι : (ι : ℝ) = c * ιf n k := by exact_mod_cast (Nat.div_mul_cancel hdvd).symm
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  refine ⟨L.image fun ν cl => ((c : ℕ) : ℤ) * ν cl,
    Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, Finset.mem_image.2 ⟨L, hL, rfl⟩⟩, ?_⟩
  intro b' hb' hb'p hb'min
  obtain ⟨hle, ν₀, hν₀, heq⟩ := hLb b' hb' hb'p hb'min
  have hsum : ∀ ν : (Fin n → ZMod N) → ℤ, ∑ cl, ((((c : ℕ) : ℤ) * ν cl : ℤ) : ℝ) * b' (μ cl) (μ cl) =
      c * ∑ cl, (ν cl : ℝ) * b' (μ cl) (μ cl) := fun ν => by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun cl _ => ?_; push_cast; ring
  have hlhs : (ι : ℝ) * φ.evalZ b' = c * ((ιf n k : ℝ) * φ.evalZ b') := by rw [hcι]; ring
  refine ⟨fun ν' hν' => ?_, ⟨_, Finset.mem_image_of_mem _ hν₀, by rw [hsum, hlhs, heq]⟩⟩
  obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.1 hν'
  rw [hsum, hlhs]
  exact mul_le_mul_of_nonneg_left (hle ν hν) hc0
end GlobalTheory.UPoinc
