-- Prove2me | solution 1 for GlobalTheory.DegVol.RefCov.covol_ref
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:24:12.287779+00:00
-- url     : https://prove2.me/submissions/565ab573-6422-494f-8e20-5c63e8e9bd97

import Mathlib
import Definitions.hex_07.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AtPBijective
import Definitions.hex_69.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommonStabilizerSetEqRangeNormalForm
import Definitions.hex_90.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummary
import Definitions.hex_5d.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormCongruenceLiftSmallGroup
import Definitions.hex_72.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFundIpow
import Definitions.hex_d3.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFundSkew
import Definitions.hex_b5.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LebesgueCommonStabilizerEqRadicalLeviMap
import Definitions.hex_d1.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoordOfMemXa
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsBlockOfFrame
import Definitions.hex_8f.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RefLatticeStabilizerMiddleBottomLayersStatement
import Definitions.hex_48.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniqueMulMemBoxTriangularLayersStatement
import Definitions.hex_b4.hex_03.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommonStabilizerFromCoordinatesProductLawStatement
import Definitions.hex_4d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingCommonStabilizerCoordinatesAtPlStatement
import Definitions.hex_76.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasureCommonStabilizerCoordsBoxImageStatement
import Definitions.hex_bb.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealFrameAutomorphismUnitriangularRowsCoordsStatement
import Definitions.hex_d0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselModelMatrixSkewCoordinatesRationalAutStatement
import Definitions.hex_a1.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealisationMemStandardMiddleSpaceStatement
import Definitions.hex_75.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnimodularTraceOnMiddleSpaceLiftStatement
import Definitions.hex_b5.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFundamentalSetRowsMiddleSpaceStatement
import Definitions.hex_a5.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LayerCovolumeProductPowTwoSidedBoundsStatement
import Definitions.hex_4f.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeReferenceLatticeStabiliserBounds
import Theorems.hex_56.hex_4d.Thm_GlobalTheory_DegVol_RefCov_exu_pi
import Theorems.hex_87.hex_ff.Thm_GlobalTheory_DegVol_RefCov_exu_prod
import Theorems.hex_d6.hex_90.Thm_GlobalTheory_DegVol_RefCov_exu_image
import Theorems.hex_c1.hex_7d.Thm_GlobalTheory_DegVol_RefCov_card_top
import Theorems.hex_66.hex_ce.Thm_GlobalTheory_DegVol_RefCov_card_UT
import Theorems.hex_71.hex_5a.Thm_GlobalTheory_DegVol_RefCov_rset_eq
import Theorems.hex_ed.hex_04.Thm_GlobalTheory_DegVol_RefCov_exists_CC
import Theorems.hex_20.hex_ef.Thm_GlobalTheory_DegVol_RefCov_CC_law
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_db.hex_36.Thm_GlobalTheory_Amp_NfMid_inv_mem
import Theorems.hex_5d.hex_58.Thm_GlobalTheory_DegCnt_IdealPow_mul_mem
import Theorems.hex_6e.hex_26.Thm_GlobalTheory_DegCnt_LiftS_e_mem_II
import Theorems.hex_2f.hex_59.Thm_GlobalTheory_DegCnt_LiftS_ipow_star
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_DegCnt_NFGeom_e_mem_II
import Theorems.hex_58.hex_a5.Thm_GlobalTheory_DegVol_RealMat_mat_unique
import Theorems.hex_bd.hex_25.Thm_GlobalTheory_DegVol_RealMat_phi_zero
import Theorems.hex_e5.hex_1a.Thm_GlobalTheory_DegVol_RealMat_real_points
import Theorems.hex_e4.hex_e5.Thm_GlobalTheory_DegVol_TopLayer_top_layer
import Theorems.hex_2d.hex_4c.Thm_GlobalTheory_IdealFund_exists_fund_ipow
import Theorems.hex_78.hex_43.Thm_GlobalTheory_RowStab_e_mem_II
import Theorems.hex_d7.hex_0f.Thm_GlobalTheory_SkewFund_exists_fund_skew
import Theorems.hex_61.hex_76.Thm_GlobalTheory_T_besselModelMatrix_skew_coordinates_rational_aut
import Theorems.hex_cc.hex_77.Thm_GlobalTheory_T_commonStabilizerFromCoordinates_product_law
import Theorems.hex_7b.hex_79.Thm_GlobalTheory_T_existsUnique_mul_mem_box_triangular_layers
import Theorems.hex_f9.hex_e0.Thm_GlobalTheory_T_exists_fundamental_set_rows_middleSpace
import Theorems.hex_07.hex_1b.Thm_GlobalTheory_T_exists_unimodular_trace_on_middleSpace_lift
import Theorems.hex_32.hex_63.Thm_GlobalTheory_T_layer_covolume_product_pow_two_sided_bounds
import Theorems.hex_f8.hex_63.Thm_GlobalTheory_T_measurePreserving_commonStabilizerCoordinatesAtPlace
import Theorems.hex_43.hex_0e.Thm_GlobalTheory_T_measure_commonStabilizerCoords_box_image
import Theorems.hex_d2.hex_04.Thm_GlobalTheory_T_realFrame_automorphism_unitriangular_rows_coords
import Theorems.hex_9e.hex_f9.Thm_GlobalTheory_T_realisation_mem_standard_middle_space
import Theorems.hex_de.hex_82.Thm_GlobalTheory_T_refLatticeStabilizer_middle_bottom_layers
import Theorems.hex_6b.hex_42.Thm_GlobalTheory_mem_prodLpLattice
import Theorems.hex_7b.hex_f1.Thm_P2M_GlobalTheory_DegVol_RefCov_usage__0eca9b45d067
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.mem_prodLpLattice
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.DegVol
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.DegVol GlobalTheory.DegVol.RefCov
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {H : HermSpace K V} {r : ℕ} {N : NF H r} {k : ℕ} {ι : Type}
  {σ : ι → (K →+* ℂ)} {ρ : ℝ} {β : Fin r → ℕ} {Φ : ι → V → Fin (2 * r + k + 1) → ℂ} {z z' : ι → Fin (2 * r + k + 1) → ℂ}
  {g : ι → Mat k r}
namespace GlobalTheory.DegVol.RefCov
theorem _root_.solution : ∀ (K V : Type) [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (H : HermSpace K V), Formalism.HermitianLatticesTheory.IsCMUnram K → ∀ (r : ℕ), ∀ (N : NF H r) (k : ℕ) (ι : Type) [Fintype ι] (σ : ι → (K →+* ℂ)) (β : Fin r → ℕ) (Φ : ι → V → Fin (2 * r + k + 1) → ℂ) (z z' : ι → Fin (2 * r + k + 1) → ℂ) (g : ι → Mat k r), IsPlaces σ → Module.finrank K V = 2 * r + k + 1 → (∀ v, IsFrameOf N k (σ v) (2 * Formalism.HermitianLatticesTheory.vInv K) β (Φ v) (z v) (z' v) (g v)) → (Ideal.absNorm N.𝔡 : ℝ) = (2 * Formalism.HermitianLatticesTheory.vInv K) ^ (2 * Fintype.card ι) → 1 ≤ Formalism.HermitianLatticesTheory.vInv K → ∀ L : Submodule (𝓞 K) V, IsUnimodMod H L (uPerp N.F N.F') (II N.F N.F') → N.F.z ∈ L → ∃ Ω : Set (ι → Mt k r), IsFund (realPts Φ (N.Gam (N.Ref L) : Set (V ≃ₗ[K] V))) (RP k r g) Ω ∧ ENNReal.ofReal (Formalism.HermitianLatticesTheory.vInv K ^ (k * (r - N.j) * Fintype.card ι) / (8 * Formalism.HermitianLatticesTheory.vInv K) ^ (2 * (r + 1) ^ 2 * Fintype.card ι)) ≤ Measure.pi (fun _ : ι => lebR0 k r N.j β) Ω ∧ Measure.pi (fun _ : ι => lebR0 k r N.j β) Ω ≤ ENNReal.ofReal (Formalism.HermitianLatticesTheory.vInv K ^ (k * (r - N.j) * Fintype.card ι) * (8 * Formalism.HermitianLatticesTheory.vInv K) ^ (2 * (r + 1) ^ 2 * Fintype.card ι)) := by
  intro K V _ _ _ _ _ _ _ _ H hK r N k ι _ σ β Φ z z' g hσ hd hF hN hv L hL hz
  set ρ : ℝ := 2 * Formalism.HermitianLatticesTheory.vInv K with hρ
  have hρ0 : 0 < ρ := by rw [hρ]; linarith
  obtain ⟨w₀⟩ : Nonempty (InfinitePlace K) := inferInstance
  obtain ⟨v₀, -⟩ := hσ.2 w₀
  obtain ⟨c₀, hc₀⟩ := (hF v₀).2.2.2.2.1
  obtain ⟨m1, -, m3, -⟩ := RealMat.real_points K V H hK r N k ι σ β Φ z z' g hσ hd hF
  obtain ⟨t1, t2⟩ := TopLayer.top_layer K V H hK r N k ι σ β Φ z z' g hσ hd hF L hL hz
  obtain ⟨d1, d2, d3, d4⟩ := GlobalTheory.T.refLatticeStabilizer_middle_bottom_layers K V H hK r N L hL hz
  obtain ⟨HW, hB, hdW, hU⟩ := GlobalTheory.T.exists_unimodular_trace_on_middleSpace_lift K V H hK r N L hL
  have htop := fun v => GlobalTheory.T.realFrame_automorphism_unitriangular_rows_coords K V H r N k (σ v) ρ β (Φ v) (z v) (z' v) (g v) hρ0 (hF v)
  have hskew := fun v => GlobalTheory.T.besselModelMatrix_skew_coordinates_rational_aut K V H r N k (σ v) ρ β (Φ v) (z v) (z' v) (g v) hρ0 (hF v)
  have hne : ∀ n : ℕ, ∀ v : ι, ((ρ ^ n : ℝ) : ℂ) ≠ 0 := fun n _ => by exact_mod_cast (pow_pos hρ0 n).ne'
  choose F₁ hF₁m hF₁ hF₁v using fun i : UTin β => IdealFund.exists_fund_ipow K hK ι σ hσ N.𝔡
    ((i.1.1.1.val : ℤ) - i.1.1.2.val) (fun _ => ((ρ ^ (i.1.1.2.val - i.1.1.1.val) : ℝ) : ℂ)) N.𝔡_ne (hne _)
  choose F₂ hF₂m hF₂ hF₂v using fun b : {a : Fin r // N.j ≤ a.val} => GlobalTheory.T.exists_fundamental_set_rows_middleSpace K V H hK N.Wn HW k r ι σ Φ hB hσ
    (by omega) (fun v => (hF v).1) (fun v => GlobalTheory.T.realisation_mem_standard_middle_space K V H r N k (σ v) ρ β (Φ v) (z v) (z' v) (g v) hρ0 (hF v))
    L N.𝔡 (-((r : ℤ) - b.1.val)) (ρ ^ (r - b.1.val)) hU N.𝔡_ne (pow_pos hρ0 _)
  choose F₃ hF₃m hF₃ hF₃v using fun p : {p : UT r // N.j ≤ p.1.1.val} => IdealFund.exists_fund_ipow K hK ι σ hσ N.𝔡
    (-((r : ℤ) - p.1.1.1.val) - ((r : ℤ) - p.1.1.2.val))
    (fun _ => ((ρ ^ ((r - p.1.1.1.val) + (r - p.1.1.2.val)) : ℝ) : ℂ)) N.𝔡_ne (hne _)
  choose F₄ hF₄m hF₄ hF₄l hF₄u using fun a : {a : Fin r // N.j ≤ a.val} => SkewFund.exists_fund_skew K hK ι σ hσ N.𝔡
    (r - a.1.val) N.𝔡_ne N.𝔡_star hN hv
  obtain ⟨hΩm, hΩv⟩ := GlobalTheory.T.measure_commonStabilizerCoords_box_image ι k r N.j β hc₀.2.2.2.1 hc₀.2.2.2.2.1 (GlobalTheory.T.measurePreserving_commonStabilizerCoordinatesAtPlace ι k r N.j β) F₁ F₂ F₃ F₄
    hF₁m hF₂m hF₃m hF₄m _ rfl
  refine ⟨_, ⟨hΩm, fun x hx => ?_⟩, ?_⟩
  · obtain ⟨q, rfl⟩ := exists_CC hF x hx
    have hex : ∀ s ∈ N.Gam (N.Ref L), ∃ p : Crd ι k r N.j β, ∀ v x, crd k r N.j β (atP p v) *ᵥ Φ v x = Φ v (s x) := by
      intro s hs
      obtain ⟨m, hm, -⟩ := m1 s
      obtain ⟨p, rfl⟩ := exists_CC hF m (m3 ⟨s, hs.1, hm⟩)
      exact ⟨p, hm⟩
    have hu0 : ∀ (s : V ≃ₗ[K] V) (p : Crd ι k r N.j β), (∀ v x, crd k r N.j β (atP p v) *ᵥ Φ v x = Φ v (s x)) →
        (∀ a : Fin r, s (N.F.e a.castSucc) = N.F.e a.castSucc) → p.1 = 0 := by
      intro s p hp he
      funext i v
      have := (htop v s _ (hp v)).1 i 0 (by simp [he])
      simpa [atP] using this
    have h10 : ∀ (p : Crd ι k r N.j β), p.1 = 0 → ∀ v, (atP p v).1 = 0 := fun p h v =>
      funext fun i => congrFun (congrFun h i) v
    have h20 : ∀ (p : Crd ι k r N.j β), p.2.1 = 0 → ∀ v, (atP p v).2.1 = 0 := fun p h v =>
      funext fun i => congrFun (congrFun h i) v
    have hcast : ∀ a : Fin r, -(2 * ((r - a.val : ℕ) : ℤ)) = -((r : ℤ) - a.val) - ((r : ℤ) - a.val) := fun a => by
      have := a.2; omega
    refine GlobalTheory.T.existsUnique_mul_mem_box_triangular_layers (ι → Mat k r) (UTin β) _ _ _ (fun l => l.1.1.2.val - l.1.1.1.val) CC
      (realPts Φ (N.Gam (N.Ref L) : Set (V ≃ₗ[K] V))) _ F₁ _ (Set.pi Set.univ F₂) _
      (Set.pi Set.univ F₃ ×ˢ Set.pi Set.univ F₄) ?_ ?_ (CC_law hF) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (fun i => exu_image (hF₁ i)) (exu_pi fun i => exu_image (hF₂ i))
      (exu_prod (exu_pi fun i => exu_image (hF₃ i)) (exu_pi fun i => exu_image (hF₄ i))) q
    · exact fun p p' h => usage₂.1 (funext fun v => (rset_eq hF v).2.2 (congrFun h v))
    · exact funext fun v => (GlobalTheory.T.commonStabilizerFromCoordinates_product_law k r N.j β).1
    · rintro m ⟨s, hs, hm⟩
      exact exists_CC hF m (m3 ⟨s, hs.1, hm⟩)
    · exact ⟨1, one_mem _, fun v x => Matrix.one_mulVec _⟩
    · rintro a ⟨s, hs, ha⟩ b ⟨t, ht, hb⟩
      refine ⟨s * t, mul_mem hs ht, fun v x => ?_⟩
      have := (Matrix.mulVec_mulVec (Φ v x) (Matrix.of (a v)) (Matrix.of (b v))).symm
      rw [hb, ha] at this
      exact this
    · rintro a ⟨s, hs, ha⟩
      obtain ⟨b, hb, -⟩ := m1 s⁻¹
      refine ⟨b, ⟨s⁻¹, inv_mem hs, hb⟩, funext fun v => RealMat.mat_unique (hF v).1 fun x => ?_⟩
      have := (Matrix.mulVec_mulVec (Φ v x) (Matrix.of (b v)) (Matrix.of (a v))).symm
      rw [ha, hb] at this
      refine this.trans ?_
      simp
    · rintro p ⟨s, hs, hp⟩ i
      obtain ⟨u, h1, h2, -⟩ := t1 s hs _ _ i.1.2
      exact ⟨u _, h2 _, funext fun v => ((htop v s _ (hp v)).1 i u h1).symm⟩
    · rintro p ⟨s, hs, hp⟩ h1 b -
      obtain ⟨y, hy, h⟩ := d1 s hs ((htop v₀ s _ (hp v₀)).2.1 (h10 p h1 v₀)) b.1 b.2
      exact ⟨y, hy, funext fun v => ((htop v s _ (hp v)).2.2 (h10 p h1 v) b y h).symm⟩
    · rintro p ⟨s, hs, hp⟩ h1 h2
      have h := fun v => hskew v s _ (hp v) (h10 p h1 v) (h20 p h2 v)
      have h3 := d3 s hs ((htop v₀ s _ (hp v₀)).2.1 (h10 p h1 v₀)) (h v₀).1
      refine ⟨fun i _ => ⟨_, (h3 i.1.1.1 i.1.1.2 i.2 (i.2.trans (le_of_lt i.1.2))).1, funext fun v => ((h v).2.1 i).symm⟩,
        fun a _ => ⟨_, ⟨?_, (h3 a.1 a.1 a.2 a.2).2⟩, funext fun v => ((h v).2.2 a).symm⟩⟩
      rw [hcast]
      exact (h3 a.1 a.1 a.2 a.2).1
    · rintro i _ ⟨t, ht, rfl⟩
      obtain ⟨s, hs, h⟩ := t2 _ _ i.1.2 i.2 t ht
      obtain ⟨p, hp⟩ := hex s hs
      refine ⟨p, ⟨s, hs, hp⟩, funext fun l => funext fun v => ?_⟩
      have := (htop v s _ (hp v)).1 l (Pi.single i.1.1.1 (if l.1.1.2 = i.1.1.2 then t else 0))
        (by rw [h]; simp [Pi.single_apply])
      refine this.trans ?_
      by_cases hl : l = i
      · subst hl; simp
      · rw [@Pi.single_eq_of_ne _ _ _ (fun a b => Classical.propDecidable (a = b)) _ _ hl]
        by_cases h1 : l.1.1.1 = i.1.1.1
        · have h2 : l.1.1.2 ≠ i.1.1.2 := fun h2 => hl (Subtype.ext (Subtype.ext (Prod.ext h1 h2)))
          simp [h2]
        · simp [Pi.single_eq_of_ne h1]
    · intro b hb
      choose y hy hyb using fun a => hb a trivial
      obtain ⟨s, hs, he, h⟩ := d2 (fun a => if h : N.j ≤ a.val then y ⟨a, h⟩ else 0) fun a => by
        by_cases h : N.j ≤ a.val
        · rw [dif_pos h]; exact hy ⟨a, h⟩
        · rw [dif_neg h]; exact Submodule.zero_mem _
      obtain ⟨p, hp⟩ := hex s hs
      have h1 := hu0 s p hp he
      refine ⟨p, ⟨s, hs, hp⟩, h1, funext fun a => ?_⟩
      rw [← hyb a]
      funext v
      refine (htop v s _ (hp v)).2.2 (h10 p h1 v) a (y a) ?_
      have := h a.1 a.2
      rwa [dif_pos a.2] at this
    · rintro d ⟨hd1, hd2⟩
      choose t ht htd using fun a => hd1 a trivial
      choose t' ht' htd' using fun a => hd2 a trivial
      let S : Fin r → Fin r → K := fun a b =>
        if h : N.j ≤ a.val ∧ N.j ≤ b.val then
          if h1 : a < b then t ⟨⟨(a, b), h1⟩, h.1⟩ else if h2 : b < a then -star (t ⟨⟨(b, a), h2⟩, h.2⟩) else t' ⟨a, h.1⟩
        else 0
      have hS : ∀ a b, S a b ∈ ipow N.𝔡 (-((r : ℤ) - a.val) - ((r : ℤ) - b.val)) ∧ S a b + star (S b a) = 0 := by
        intro a b
        by_cases h : N.j ≤ a.val ∧ N.j ≤ b.val
        · rcases lt_trichotomy a b with h1 | rfl | h1
          · simp only [S, dif_pos h, dif_pos h.symm, dif_pos h1, dif_neg h1.not_gt]
            exact ⟨ht ⟨⟨(a, b), h1⟩, h.1⟩, by simp⟩
          · simp only [S, dif_pos h, dif_neg (lt_irrefl a)]
            rw [← hcast]
            exact ht' ⟨a, h.1⟩
          · simp only [S, dif_pos h, dif_pos h.symm, dif_pos h1, dif_neg h1.not_gt]
            refine ⟨neg_mem (LiftS.ipow_star _ N.𝔡_ne N.𝔡_star _ ?_), by simp⟩
            rw [show -((r : ℤ) - a.val) - ((r : ℤ) - b.val) = -((r : ℤ) - b.val) - ((r : ℤ) - a.val) by ring]
            exact ht ⟨⟨(b, a), h1⟩, h.2⟩
        · simp [S, dif_neg h, dif_neg (mt And.symm h)]
      obtain ⟨s, hs, he, h⟩ := d4 S hS
      obtain ⟨p, hp⟩ := hex s hs
      have h1 := hu0 s p hp he
      have h2 : p.2.1 = 0 := by
        funext b v
        refine ((htop v s _ (hp v)).2.2 (h10 p h1 v) b 0 ?_).trans ?_
        · rw [h b.1 b.2, add_sub_cancel_left, sub_zero]
          refine Submodule.sum_mem _ fun a _ => ?_
          by_cases ha : N.j ≤ a.val
          · exact Submodule.smul_mem _ _ (NFGeom.e_mem_II N a ha)
          · simp [ha]
        · funext l
          simp [RealMat.phi_zero (hF v).1]
      have hSB : ∀ a b : Fin r, N.j ≤ a.val → N.j ≤ b.val → H.B (s (N.ist b)) (N.ist a) = S a b := by
        intro a b ha hb
        rw [h b hb]
        simp only [map_add, map_sum, map_smul, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
          N.ist_iso b a hb ha, N.ist_e _ a ha]
        simp [ha]
      have h3 := fun v => hskew v s _ (hp v) (h10 p h1 v) (h20 p h2 v)
      have h4 : p = (0, 0, d) := by
        refine Prod.ext h1 (Prod.ext h2 (Prod.ext ?_ ?_))
        · funext i v
          have hi : N.j ≤ i.1.1.2.val := i.2.trans (le_of_lt i.1.2)
          refine ((h3 v).2.1 i).trans ?_
          rw [hSB _ _ i.2 hi]
          simp only [S, dif_pos (And.intro i.2 hi), dif_pos i.1.2]
          exact congrFun (htd i) v
        · funext a v
          refine ((h3 v).2.2 a).trans ?_
          rw [hSB _ _ a.2 a.2]
          simp only [S, dif_pos (And.intro a.2 a.2), dif_neg (lt_irrefl a.1)]
          exact congrFun (htd' a) v
      exact h4 ▸ ⟨s, hs, hp⟩
  · have hsc : ∀ (n : ℕ) (m : ℤ), m = -(n : ℤ) → (Ideal.absNorm N.𝔡 : ℝ) ^ m * (ρ ^ n) ^ (2 * Fintype.card ι) = 1 := by
      rintro n _ rfl
      rw [hN, _root_.zpow_neg, _root_.zpow_natCast, ← pow_mul, ← pow_mul, mul_comm n]
      exact inv_mul_cancel₀ (pow_pos hρ0 _).ne'
    have hsc' : ∀ (n : ℕ) (m : ℤ), m = -(n : ℤ) → Formalism.HermitianLatticesTheory.vInv K ^ Fintype.card ι * (Ideal.absNorm N.𝔡 : ℝ) ^ m *
        ∏ _v : ι, ‖((ρ ^ n : ℝ) : ℂ)‖ ^ 2 = Formalism.HermitianLatticesTheory.vInv K ^ Fintype.card ι := by
      intro n m h
      rw [Finset.prod_const, Finset.card_univ, Complex.norm_real, Real.norm_of_nonneg (pow_pos hρ0 n).le, ← pow_mul,
        mul_assoc, hsc n m h, mul_one]
    have e1 : ∀ i, volume (F₁ i) = ENNReal.ofReal (Formalism.HermitianLatticesTheory.vInv K ^ Fintype.card ι) := fun i => by
      rw [hF₁v, hsc']
      have : i.1.1.1.val < i.1.1.2.val := i.1.2
      omega
    have e2 : ∀ i, volume (F₂ i) = ENNReal.ofReal ((Formalism.HermitianLatticesTheory.vInv K ^ Fintype.card ι) ^ (k + 1)) := fun i => by
      rw [hF₂v, mul_assoc, hsc, mul_one]
      have := i.1.2
      omega
    have e3 : ∀ i, volume (F₃ i) = ENNReal.ofReal (Formalism.HermitianLatticesTheory.vInv K ^ Fintype.card ι) := fun i => by
      rw [hF₃v, hsc']
      have := i.1.1.1.2
      have := i.1.1.2.2
      omega
    rw [hΩv]
    simp only [e1, e2, e3, Finset.prod_const, Finset.card_univ, card_top]
    refine GlobalTheory.T.layer_covolume_product_pow_two_sided_bounds _ _ k r _ _ _ _ hv (Nat.sub_le _ _) (card_UT r _) (card_UT r _) ?_ ?_
    · rw [← card_top, ← Finset.card_univ (α := {a : Fin r // N.j ≤ a.val}), ← Finset.prod_const]
      exact Finset.prod_le_prod' fun i _ => hF₄l i
    · rw [← card_top, ← Finset.card_univ (α := {a : Fin r // N.j ≤ a.val}), ← Finset.prod_const]
      exact Finset.prod_le_prod' fun i _ => hF₄u i
end GlobalTheory.DegVol.RefCov
