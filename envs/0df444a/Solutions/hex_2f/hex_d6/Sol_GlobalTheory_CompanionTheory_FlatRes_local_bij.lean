-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FlatRes.local_bij
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T19:47:13.592804+00:00
-- url     : https://prove2.me/submissions/6e8f549e-61b0-4a65-8ea4-669fea2a4380

import Mathlib
import Definitions.hex_bd.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_ModFSW
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_4e.hex_21.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocVan
import Definitions.hex_c1.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmulMPull
import Definitions.hex_95.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemBiInf
import Definitions.hex_79.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatOfEtalePoly
import Definitions.hex_0a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalProjectiveModel
import Definitions.hex_94.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothModelRestrictionBijective
import Theorems.hex_32.hex_f3.Thm_GlobalTheory_CompanionTheory_FlatRes_tens_of_bij
import Theorems.hex_94.hex_92.Thm_GlobalTheory_CompanionTheory_FlatRes_bij_of_tens
import Theorems.hex_e4.hex_22.Thm_GlobalTheory_CompanionTheory_FlatRes_crit_top
import Theorems.hex_75.hex_25.Thm_GlobalTheory_CompanionTheory_FlatRes_topBot_bij
import Theorems.hex_a9.hex_5f.Thm_CrystallineSemistableComparison_B_ClD_h0
import Theorems.hex_be.hex_51.Thm_CrystallineSemistableComparison_P_prism
import Theorems.hex_85.hex_3b.Thm_CrystallineSemistableComparison_P_pull_comp
import Theorems.hex_ef.hex_70.Thm_CrystallineSemistableComparison_Pb_loc_bc
import Theorems.hex_b7.hex_a6.Thm_CrystallineSemistableComparison_Pb_poly_all
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_69.hex_74.Thm_GlobalTheory_CechPic_pull_comp
import Theorems.hex_b8.hex_62.Thm_GlobalTheory_CompanionTheory_ChartMaps_good
import Theorems.hex_bc.hex_37.Thm_GlobalTheory_CompanionTheory_CosieveBC_tens_of_bij
import Theorems.hex_e6.hex_ca.Thm_GlobalTheory_CompanionTheory_DisoHm_idM_bij
import Theorems.hex_61.hex_c5.Thm_GlobalTheory_CompanionTheory_FlatChartP_exists_flat_chart
import Theorems.hex_38.hex_9e.Thm_GlobalTheory_CompanionTheory_UntiltRegular_key
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_dc.hex_af.Thm_GlobalTheory_EffCartierData_pull_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_4e.hex_8d.Thm_GlobalTheory_LogCris_IsFirstChernClassOfLineBundle_pull
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_49.hex_a4.Thm_GroundTheory_LocalField_WeilGroup_ext
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c
import Theorems.hex_f5.hex_6c.Thm_P2M_UpperTheory_Reformulated_B_MinpolyProductMap_map_minpoly_eq_prod__9725ff92c9ad
import Theorems.hex_53.hex_fa.Thm_P2M_UpperTheory_Reformulated_B_Qe30_transfer_of_comp_subtype__a00e7277f14f
import Theorems.hex_55.hex_d6.Thm_P2M_UpperTheory_Reformulated_B_Qp1_exists_limit_of_approx__0e8cc604b966
import Theorems.hex_37.hex_96.Thm_P2M_UpperTheory_Reformulated_B_RamificationLowerIndex_ramificationIndex_mul_lowerIndex_restrictNormalHom__56df8d42432e
import Theorems.hex_b2.hex_2c.Thm_P2M_UpperTheory_Reformulated_B_Ydb5_existsUnique_fixedPoint__f2868b5b329d
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Ls CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.LsG GlobalTheory.CompanionTheory.DisoHm
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FlatRes
variable {O R : Type} [CommRing O] [CommRing R] {I : Ideal R} {X : Scheme.{0}}
namespace GlobalTheory.CompanionTheory.FlatRes
theorem _root_.solution (γ : DividedPowers I) (p : ℕ) (hp : p ≠ 0) (hn : IsNilpotent (p : R)) (q : X ⟶ Spec (CommRingCat.of O))
    (κ : O →+* R ⧸ I) {V : X.Opens} {d : ℕ} (c : Coord q V d)
    (h : St (γ := γ) (p := p) (q := q) (κ := κ) FlatT {V} ≤ St ⊤ {V}) (j : ℕ) :
    Function.Bijective ((incl h).o.pull j) := by
  obtain ⟨c', hF, -⟩ := GlobalTheory.CompanionTheory.FlatChartP.exists_flat_chart γ p hp hn q κ c
  have hg := GlobalTheory.CompanionTheory.ChartMaps.good c'
  have hQa : ∀ T, St (γ := γ) (p := p) (q := q) (κ := κ) ⊤ {V} T → InU V T := by
    rintro T ⟨-, W, rfl, hW⟩
    exact hW
  have hQf : ∀ T, St (γ := γ) (p := p) (q := q) (κ := κ) FlatT {V} T → InU V T := by
    rintro T ⟨-, W, rfl, hW⟩
    exact hW
  have hDa : St (γ := γ) (p := p) (q := q) (κ := κ) ⊤ {V} c'.D := ⟨trivial, V, rfl, c'.inV⟩
  have hDf : St (γ := γ) (p := p) (q := q) (κ := κ) FlatT {V} c'.D := ⟨hF, V, rfl, c'.inV⟩
  obtain ⟨PA, hPA⟩ := poly_all γ p hp q κ ⊤ (Or.inl rfl) {V}
  obtain ⟨PF, hPF⟩ := poly_all γ p hp q κ FlatT (Or.inr rfl) {V}
  let E := c'.frame hg _ hQa hDa
  let E' := c'.frame hg _ hQf hDf
  let e : E.D ⟶ (incl h).G.obj E'.D := ObjectProperty.homMk (𝟙 c'.D)
  have he : (incl h).Fr E E' e := by
    intro i T s s'
    rfl
  have key := loc_bc (R := R) (R' := R) (m := incl h) PA PF E E' e he (fun _ => Function.injective_id) (ι := Unit) (fun _ => R)
    (fun _ => LinearMap.id) (fun _ _ => IdF.top _) (fun _ _ => IdF.bot _) (fun _ => IdF.top _) (fun _ => IdF.bot _) 0
    (fun _ => ⟨fun _ _ _ _ => trivial, fun r _ => crit_top PA r, fun r _ => (hPA r).2.1⟩)
    ⟨fun _ _ _ _ => trivial, fun r _ => crit_top PF r, fun r _ => (hPF r).2.1⟩
    (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ x hx => by
      have h0 : x = 0 := hx
      rw [h0, map_zero, mul_zero]
      exact Ideal.zero_mem _)
    (fun r' _ _ => by
      refine tens_of_bij (R := R) LinearMap.id Function.bijective_id _ (fun n x => ?_)
      obtain ⟨x, hx⟩ := x
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
      rfl) j
  have b1 := bij_of_tens _ key
  let Ma := toSq (IdF.top (sP (St (γ := γ) (p := p) (q := q) (κ := κ) ⊤ {V})).A) (IdF.bot _) (fun _ => rfl)
  let Mf := toSq (IdF.top (sP (St (γ := γ) (p := p) (q := q) (κ := κ) FlatT {V})).A) (IdF.bot _) (fun _ => rfl)
  have ta : Function.Bijective (Ma.pull j) := idM_bij Ma.τ Ma.nat (fun T => topBot_bij _) j
  have tf : Function.Bijective (Mf.pull j) := idM_bij Mf.τ Mf.nat (fun T => topBot_bij _) j
  refine (Function.Bijective.of_comp_iff' tf _).1 ?_
  have b2 := b1.comp ta
  convert b2 using 1
  funext x
  let sc := (incl h).sqC (1 : R) (a := IdF.top _) (b := IdF.bot _) (a' := IdF.top _) (b' := IdF.bot _) (fun _ _ _ => trivial) (fun T x hx => by
      have h0 : x = 0 := hx
      rw [h0, map_zero, mul_zero]
      exact Ideal.zero_mem _)
  refine ((CrystallineSemistableComparison.P.pull_comp (σ'' := RingHom.id R) (incl h).o Mf j x).1).symm.trans
    (Eq.trans ?_ ((CrystallineSemistableComparison.P.pull_comp (σ'' := RingHom.id R) Ma sc j x).1))
  refine CrystallineSemistableComparison.P.prism (σ := RingHom.id R) (CH.Mor.comp (σ'' := RingHom.id R) (incl h).o Mf)
    (CH.Mor.comp (σ'' := RingHom.id R) Ma sc) (𝟙 _) (fun T y => ?_) j x
  refine Subtype.ext ?_
  exact congrArg (Ideal.Quotient.mk _) (by
    rw [map_one]
    exact one_mul _)
end GlobalTheory.CompanionTheory.FlatRes
