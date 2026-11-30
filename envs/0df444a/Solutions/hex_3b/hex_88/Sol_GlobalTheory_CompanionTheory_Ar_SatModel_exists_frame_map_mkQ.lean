-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.SatModel.exists_frame_map_mkQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T21:33:20.212198+00:00
-- url     : https://prove2.me/submissions/8fcf928b-64ab-411a-945d-735ffdcbcf41

import Mathlib
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_97.hex_d7.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatLineGenerator
import Definitions.hex_99.hex_a0.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CardComapMulFinsumEqFinsumFibres
import Definitions.hex_ff.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagModelStatementHoldsStatement
import Definitions.hex_5c.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SegreRefineLineBundlesStatement
import Definitions.hex_54.hex_61.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptBlockRefinementStatement
import Definitions.hex_6a.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelDominantHodgeStatement
import Definitions.hex_82.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieOmegaLatticeVectorBundleStatement
import Definitions.hex_62.hex_41.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeEigenVectorBundleStatement
import Definitions.hex_03.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenspaceDecompositionInternalStatement
import Definitions.hex_d0.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LabelEmbeddingInjectiveStatement
import Definitions.hex_b8.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIsLocalRingIsFractionRingStalk
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_13.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsRegularSectionGenerator
import Definitions.hex_1f.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LawsProved
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_ce.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullCub
import Definitions.hex_38.hex_53.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericCoordsDescendSubfield
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_35.hex_5a.Thm_GlobalTheory_CompanionTheory_Ar_CoordMap_val_injective
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_b4.hex_f8.Thm_GlobalTheory_CompanionTheory_Ar_RegSec_val_injective
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SatModel
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {Li : Type} [AddCommGroup Li]
  [Module Ω Li]
namespace GlobalTheory.CompanionTheory.Ar.SatModel
theorem _root_.solution {I : Type} [Finite I] {L : Lat ξ Li} {p : Cpt ξ} {V : I → Submodule Ω Li}
    (hV : iSupIndep V) (hL : L p = ⨆ s, L.inter (V s) p) {r : I → ℕ} (b₀ : ∀ s, Fin (r s) → Li)
    (hb : ∀ s, (L.inter (V s)).IsFlagVBOn {p} (b₀ s)) (σ : I) (n : ℕ) :
    ∃ (m : ℕ) (h : Fin m → Li ⧸ flagStep Ω (b₀ σ) n), (L.map (flagStep Ω (b₀ σ) n).mkQ).IsFrameAt h p := by
  classical
  haveI := Fintype.ofFinite I
  have hfr : ∀ s, ∃ B : Fin (r s) → Li, (∀ i, flagStep Ω B i = flagStep Ω (b₀ s) i) ∧
      (L.inter (V s)).IsFrameAt B p := by
    intro s
    obtain ⟨U, hU, B, hB, hf⟩ := hb s p rfl
    exact ⟨B, hB, hf p rfl hU⟩
  choose B hB hfB using hfr
  have hBV : ∀ s k, B s k ∈ V s := by
    intro s k
    have h : B s k ∈ (L.inter (V s)) p := by
      rw [(hfB s).2]
      exact Submodule.subset_span ⟨k, rfl⟩
    exact h.2
  let Bt : (Σ s, Fin (r s)) → Li := fun i => B i.1 i.2
  have hli : LinearIndependent Ω Bt := by
    rw [Fintype.linearIndependent_iff]
    rintro c hc ⟨s, k⟩
    have hz := (iSupIndep_iff_finset_sum_eq_zero_imp_eq_zero _).1 hV Finset.univ
      (fun s => ∑ k, c ⟨s, k⟩ • B s k) (fun s _ => Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hBV s k))
      (by rw [← hc, Fintype.sum_sigma])
    exact Fintype.linearIndependent_iff.1 (hfB s).1 (fun k => c ⟨s, k⟩) (hz s (Finset.mem_univ s)) k
  let kil : Set (Σ s, Fin (r s)) := Sigma.mk σ '' {k : Fin (r σ) | (k : ℕ) < n}
  have hF : flagStep Ω (b₀ σ) n = Submodule.span Ω (Bt '' kil) := by
    rw [← hB σ n, flagStep, Set.image_image]
  let e := Finite.equivFin {i // i ∉ kil}
  refine ⟨_, fun i => (flagStep Ω (b₀ σ) n).mkQ (Bt (e.symm i)), ?_, ?_⟩
  · have h1 : LinearIndependent Ω (fun i : {i // i ∉ kil} => Bt i) := hli.comp _ Subtype.val_injective
    have hd : Disjoint (Submodule.span Ω (Set.range fun i : {i // i ∉ kil} => Bt i))
        (LinearMap.ker (flagStep Ω (b₀ σ) n).mkQ) := by
      rw [Submodule.ker_mkQ, hF]
      have : (Set.range fun i : {i // i ∉ kil} => Bt i) = Bt '' kilᶜ := by
        ext x
        simp [Set.mem_image]
      rw [this]
      exact hli.disjoint_span_image disjoint_compl_left
    exact (h1.map hd).comp _ e.symm.injective
  · have hLp : L p = Submodule.span (regAt ξ p) (Set.range Bt) := by
      rw [hL, Set.range_sigma_eq_iUnion_range, Submodule.span_iUnion]
      exact iSup_congr fun s => (hfB s).2
    show (L p).map _ = _
    rw [hLp, Submodule.map_span]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      by_cases hi : i ∈ kil
      · have : (flagStep Ω (b₀ σ) n).mkQ (Bt i) = 0 := by
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hF]
          exact Submodule.subset_span ⟨i, hi, rfl⟩
        show (flagStep Ω (b₀ σ) n).mkQ (Bt i) ∈ _
        rw [this]
        exact zero_mem _
      · refine Submodule.subset_span ⟨e ⟨i, hi⟩, ?_⟩
        simp
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨_, ⟨_, rfl⟩, rfl⟩
end GlobalTheory.CompanionTheory.Ar.SatModel
