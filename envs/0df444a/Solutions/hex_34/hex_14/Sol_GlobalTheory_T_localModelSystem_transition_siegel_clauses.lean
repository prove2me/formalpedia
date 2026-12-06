-- Prove2me | solution 1 for GlobalTheory.T.localModelSystem_transition_siegel_clauses
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:11:41.910781+00:00
-- url     : https://prove2.me/submissions/aae78e23-d668-47ce-89a8-3fcd7c6e6670

import Mathlib
import Definitions.hex_0c.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LocalModelSystemTransitionSiegelClauses
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_c4.hex_6b.Def_Development_AbelianVarietyTheory_Statements_HeckeInFamilies_GenericMemChart
import Definitions.hex_ab.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LocalModelSystemTransitionSiegelClausesStatement
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_ab.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsObjTwistBySimilitude
import Theorems.hex_cd.hex_df.Thm_GlobalTheory_AbelianLocusCover_densePart_of_isPullback
import Theorems.hex_87.hex_64.Thm_GlobalTheory_AbelianLocusCover_exists_densePart
import Theorems.hex_37.hex_e7.Thm_GlobalTheory_AbelianLocusCover_exists_torsion_cover
import Theorems.hex_47.hex_ca.Thm_GlobalTheory_AbelianLocusCover_isPullback_fraction
import Theorems.hex_19.hex_fd.Thm_GlobalTheory_AbelianLocusCover_mono_of_points
import Theorems.hex_36.hex_87.Thm_GlobalTheory_AbelianLocusCover_points_eq
import Theorems.hex_6f.hex_a2.Thm_GlobalTheory_AbelianLocusMap_exists_map_top
import Theorems.hex_86.hex_f3.Thm_GlobalTheory_AbelianLocusMap_isFinite_lift_comp
import Theorems.hex_fe.hex_a6.Thm_GlobalTheory_AbelianLocusMap_isFinite_lift_restrict
import Theorems.hex_5a.hex_33.Thm_GlobalTheory_CoeffRings_coeff_isDedFrac
import Theorems.hex_b2.hex_e8.Thm_GlobalTheory_GoodRedUnitBall_goodRedExt_unitBall
import Theorems.hex_22.hex_83.Thm_GlobalTheory_LevActs_eta_nsmul
import Theorems.hex_65.hex_52.Thm_GlobalTheory_LevActs_eta_zero
import Theorems.hex_04.hex_d6.Thm_GlobalTheory_LevActs_exists_aut
import Theorems.hex_7c.hex_94.Thm_GlobalTheory_LevActs_extendsAut_of_isEmpty
import Theorems.hex_22.hex_0c.Thm_GlobalTheory_LevActs_extendsAut_up
import Theorems.hex_08.hex_c9.Thm_GlobalTheory_LevActs_isReduced_XF
import Theorems.hex_b3.hex_46.Thm_GlobalTheory_LevActs_map_unique
import Theorems.hex_44.hex_61.Thm_GlobalTheory_LevActs_mem_of_eta_eq_one
import Theorems.hex_5d.hex_d7.Thm_GlobalTheory_LevActs_mono_spMap
import Theorems.hex_39.hex_a7.Thm_GlobalTheory_LevUniq_map_to_univ_unique
import Theorems.hex_e4.hex_9b.Thm_GlobalTheory_LevelCover_sab_cancel
import Theorems.hex_13.hex_2c.Thm_GlobalTheory_LevelCover_sab_comp
import Theorems.hex_73.hex_c4.Thm_GlobalTheory_LevelCover_sec_cancel
import Theorems.hex_04.hex_c2.Thm_GlobalTheory_LevelMapField_exists_levelMap
import Theorems.hex_2d.hex_dd.Thm_GlobalTheory_Models_Cpt_Above_exists_lift
import Theorems.hex_ca.hex_c1.Thm_GlobalTheory_Models_Cpt_openImmersion_comp_structure_eq_generic
import Theorems.hex_de.hex_5e.Thm_GlobalTheory_Models_above_comp
import Theorems.hex_75.hex_4d.Thm_GlobalTheory_Models_exists_isIncl
import Theorems.hex_4c.hex_52.Thm_GlobalTheory_Models_good_pullback
import Theorems.hex_00.hex_e6.Thm_GlobalTheory_Models_isIncl_unique
import Theorems.hex_31.hex_47.Thm_GlobalTheory_Models_primeToPart_spec
import Theorems.hex_2d.hex_a3.Thm_GlobalTheory_ObjMaps_exists_sab_comp
import Theorems.hex_95.hex_c5.Thm_GlobalTheory_RaisedDescends_Cpt_j_over
import Theorems.hex_77.hex_24.Thm_GlobalTheory_RaisedDescends_isDedFrac_of_isInc
import Theorems.hex_e8.hex_2f.Thm_GlobalTheory_RaisedDescends_levComp_comp
import Theorems.hex_08.hex_29.Thm_GlobalTheory_RaisedDescends_mono_spMap_of_isDedFrac
import Theorems.hex_cb.hex_4f.Thm_GlobalTheory_RaisedTransition_isDedFrac_of_isInc
import Theorems.hex_d5.hex_71.Thm_GlobalTheory_RaisedTransition_j_over
import Theorems.hex_23.hex_da.Thm_GlobalTheory_RaisedTransition_levComp_trans
import Theorems.hex_0e.hex_01.Thm_GlobalTheory_RaisedTransition_mono_spMap_of_isDedFrac
import Theorems.hex_20.hex_41.Thm_GlobalTheory_SiegelComparison_comp_section
import Theorems.hex_df.hex_32.Thm_GlobalTheory_SiegelComparison_eq_comp_section
import Theorems.hex_bf.hex_11.Thm_GlobalTheory_SiegelComparison_exists_cancel
import Theorems.hex_72.hex_a4.Thm_GlobalTheory_SiegelComparison_exists_int_mul_mem
import Theorems.hex_e8.hex_3d.Thm_GlobalTheory_SiegelComparison_exists_levelImage
import Theorems.hex_e2.hex_e2.Thm_GlobalTheory_SiegelComparison_exists_pull
import Theorems.hex_14.hex_1f.Thm_GlobalTheory_SiegelComparison_exists_section
import Theorems.hex_ff.hex_5c.Thm_GlobalTheory_SiegelComparison_exists_square
import Theorems.hex_03.hex_36.Thm_GlobalTheory_SiegelComparison_section_comp
import Theorems.hex_68.hex_73.Thm_GlobalTheory_SiegelDataPull_siegData_pull
import Theorems.hex_c6.hex_b9.Thm_GlobalTheory_SimMb_exists_left_inv
import Theorems.hex_55.hex_c8.Thm_GlobalTheory_T_coefficientField_integers_dedekind_fractionField
import Theorems.hex_73.hex_ce.Thm_GlobalTheory_T_deeper_level_base_model_finite_over_shallower
import Theorems.hex_5f.hex_69.Thm_GlobalTheory_T_exists_finite_etale_surjective_levelMap
import Theorems.hex_8d.hex_1d.Thm_GlobalTheory_T_exists_normal_model_above_finite_cover
import Theorems.hex_a9.hex_4f.Thm_GlobalTheory_T_exists_two_inert_odd_primes_coprime_level
import Theorems.hex_8c.hex_1f.Thm_GlobalTheory_T_primeToPart_level_exists_unique_mono
import Theorems.hex_c6.hex_e7.Thm_GlobalTheory_T_pushforward_polarisationBundle_invertible_on_model
import Theorems.hex_ab.hex_05.Thm_GlobalTheory_descends_of_above
import Theorems.hex_a6.hex_2e.Thm_GlobalTheory_etale_and_surjective_of_densePart_mono_finiteEtale
import Theorems.hex_9e.hex_dd.Thm_GlobalTheory_etale_coeff_adjoin_zeta
import Theorems.hex_b1.hex_58.Thm_GlobalTheory_goodRedExt_of_isDiscreteValuationRing
import Theorems.hex_79.hex_b7.Thm_GlobalTheory_isIso_stalkMap_of_flat_of_surjectiveOnStalks
import Theorems.hex_5a.hex_ab.Thm_GlobalTheory_isNormalScheme_of_smooth
import Theorems.hex_42.hex_6c.Thm_GlobalTheory_isReduced_isNormalScheme_isLocallyNoetherian_of_smooth_over_field
import Theorems.hex_4f.hex_e3.Thm_GlobalTheory_torsion_section_extends_abLocus
import Theorems.hex_c0.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_DVR_linComb_isLB
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_92.hex_fb.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Model_j_s
import Theorems.hex_51.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_abLocusOne
import Theorems.hex_ca.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_abLocus_pullback
import Theorems.hex_76.hex_d2.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pullCubComp
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_6d.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sabComp
import Theorems.hex_1d.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sabPull
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
namespace GlobalTheory.AbelianLocusCover
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
theorem levelMap_etale (hL : Out.Laws) (hL₂ : Out.Laws2) (hL₃ : Out.Laws3) (Xo : ∀ l : Level H, Moduli D l)
    (hN : ToroidalLevelCompatibility (H := H) (D := D)) {l l₁ : Level H} (hd : l.Dvd l₁) (c : Coeff l) (c₁ : Coeff l₁) (hc : c.F ≤ c₁.F)
    (o : Obj D l (baseKA l)
      (pullback.fst (Xo l).s (spMap (IntermediateField.inclusion c.le).toRingHom) ≫ (Xo l).s))
    (m0 : ObjMap o (Xo l).univ (pullback.fst _ _))
    (o₁ : Obj D l₁ (baseKA l₁)
      (pullback.fst (Xo l₁).s (spMap (IntermediateField.inclusion c₁.le).toRingHom) ≫ (Xo l₁).s))
    (m₁ : ObjMap o₁ (Xo l₁).univ (pullback.fst _ _)) [IsReduced ((Xo l₁).XF c₁)]
    (r : (Xo l₁).XF c₁ ⟶ (Xo l).XF c) (ν : SABMap o₁.t o.t r) (hν : LevComp o₁ o r ν)
    (hr : r ≫ pullback.snd _ _ = pullback.snd _ _ ≫ spMap (IntermediateField.inclusion hc).toRingHom) :
    Etale (pullback.lift r _ hr) ∧ Surjective (pullback.lift r _ hr) := by
  obtain ⟨k, r', ν', hr', hk, hν', -, het, hsur⟩ :=
    LevelMapField.exists_levelMap hL hL₂ hL₃ E H D Xo hN l l₁ c₁ o₁ m₁ hd
  have ek : k = (IntermediateField.inclusion hc).toRingHom.comp (IntermediateField.inclusion c.le).toRingHom :=
    RingHom.ext fun x => Subtype.ext (hk x)
  subst ek
  obtain ⟨v, hv⟩ := LevelCover.sab_comp ν m0.toSABMap rfl
  have hr'' : (r ≫ pullback.fst _ _) ≫ (Xo l).s = r' ≫ (Xo l).s := by
    rw [hr', Category.assoc, pullback.condition, ← Category.assoc, hr, spMap_comp, Category.assoc]
  have e : r ≫ pullback.fst _ _ = r' :=
    (LevUniq.map_to_univ_unique hL hL₂ hL₃ E H D l l₁ (Xo l) _ _ _ _ o₁ _ _ v ν' inferInstance hr''
      ⟨fun a => by rw [hv, ← Category.assoc, hν.1 a, Category.assoc, m0.eta a, Category.assoc],
        fun a => by rw [hv, ← Category.assoc, hν.2 a, Category.assoc, m0.etaA a, Category.assoc]⟩ hν').1
  have P := (IsPullback.of_hasPullback (pullback.snd (Xo l).s (spMap (IntermediateField.inclusion c.le).toRingHom))
    (spMap (IntermediateField.inclusion hc).toRingHom)).paste_horiz (IsPullback.of_hasPullback _ _)
  rw [← spMap_comp] at P
  have e' : pullback.lift r _ hr = pullback.lift r' _ hr' ≫ P.isoPullback.inv := by
    rw [Iso.eq_comp_inv]
    apply pullback.hom_ext
    · rw [Category.assoc, P.isoPullback_hom_fst, pullback.lift_fst, pullback.lift_fst_assoc, e]
    · rw [Category.assoc, P.isoPullback_hom_snd, pullback.lift_snd, pullback.lift_snd]
  rw [e']
  exact ⟨inferInstance, inferInstance⟩
end GlobalTheory.AbelianLocusCover
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
namespace GlobalTheory.AbelianLocusCover
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
theorem abelianLocus_finite_etale : Out.Laws → Out.Laws2 → Out.Laws3 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (Xo : ∀ l : Level H, Moduli D l), ToroidalLevelCompatibility (H := H) (D := D) → ∀ (l : Level H) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model (Xo l) c β) (l₁ : Level H) (c₁ : Coeff l₁) (O₁ : Type) [CommRing O₁] (β₁ : O₁ →+* c₁.F) (Y₁ : Model (Xo l₁) c₁ β₁) (b : O →+* O₁) (π : Y₁.X ⟶ Y.X) (N : ℕ), IsDedFrac β → IsDedFrac β₁ → IsInc (c.F.val.toRingHom.comp β) (c₁.F.val.toRingHom.comp β₁) b → Etale (spMap b) → (∃ n e : ℕ, n.Prime ∧ IsUnit (n : O) ∧ N = n ^ e) → l₁.M = l.M → l₁.Mb = l.Mb → l₁.A = Nat.lcm l.A N → c.F ≤ c₁.F → (∀ x : c₁.F, ∃ (y : O₁) (z : O), z ≠ 0 ∧ x * β₁ (b z) = β₁ y) → AbOpen Y.t.G → IsTransition Y Y₁ b π → ∀ (U : Y.X.Opens) (U₁ : Y₁.X.Opens), (U : Set Y.X) = abLocus Y.t.G → (U₁ : Set Y₁.X) = abLocus Y₁.t.G → ∃ e : U₁.toScheme ⟶ pullback (U.ι ≫ Y.s) (spMap b), e ≫ pullback.fst _ _ ≫ U.ι = U₁.ι ≫ π ∧ e ≫ pullback.snd _ _ = U₁.ι ≫ Y₁.s ∧ IsFinite e ∧ Etale e ∧ Surjective e := by
  intro hL hL₂ hL₃ E _ _ _ H D Xo hN l c O _ β Y l₁ c₁ O₁ _ β₁ Y₁ b π N hβ hβ₁ hinc het ⟨n, ε, hn, hu, hNe⟩ hM hMb hA
    hc hden ⟨U', hU', hpr⟩ ⟨π', mu, r, hπ₁, hπ₂, hfin, hj, hl₁, hl₂⟩ U U₁ hU hU₁
  obtain rfl : U' = U := SetLike.coe_injective (hU'.trans hU.symm)
  obtain ⟨nY, mβ, mj, jU, ejU, _, _, _, _⟩ := exists_densePart Y hβ U' hU
  obtain ⟨nY₁, mβ₁, -, jU₁, ejU₁, p₁, p₂, p₃, p₄⟩ := exists_densePart Y₁ hβ₁ U₁ hU₁
  have hUU : π ⁻¹ᵁ U' = U₁ := by
    ext x
    rw [hU₁]
    refine Iff.trans ?_ (abLocus_pullback abLocusOne Y.t.semi mu.cart.1 x)
    rw [← hU]
    exact Iff.rfl
  subst hUU
  have := IsNormalScheme.of_pred Y.normal
  have := IsNormalScheme.of_pred Y₁.normal

  let inc : c.F →+* c₁.F := (IntermediateField.inclusion hc).toRingHom
  have hinc' : β₁.comp b = inc.comp β := RingHom.ext fun x => Subtype.ext (hinc x)
  have hinc'' : spMap β₁ ≫ spMap b = spMap inc ≫ spMap β := by rw [← spMap_comp, ← spMap_comp, hinc']
  have R : IsPullback (spMap β₁) (spMap inc) (spMap b) (spMap β) := by
    letI := β.toAlgebra
    letI := β₁.toAlgebra
    have := hβ.2.2
    have := hβ₁.2.2
    exact isPullback_fraction b inc hinc' hden
  have hs : π ≫ Y.s = Y₁.s ≫ spMap b := by
    rw [← hπ₁, ← hπ₂, Category.assoc, Category.assoc, pullback.condition]
  have hr : r ≫ pullback.snd _ _ = pullback.snd _ _ ≫ spMap inc := by
    rw [← cancel_mono (spMap β), Category.assoc, ← Y.j_s, ← Category.assoc, ← hj, Category.assoc, hs,
      ← Category.assoc, Y₁.j_s, Category.assoc, Category.assoc, hinc'']

  have w : (π ∣_ U') ≫ U'.ι ≫ Y.s = ((π ⁻¹ᵁ U').ι ≫ Y₁.s) ≫ spMap b := by
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc, hs, Category.assoc]
  let e : (π ⁻¹ᵁ U').toScheme ⟶ pullback (U'.ι ≫ Y.s) (spMap b) := pullback.lift _ _ w
  have e₁ : e ≫ pullback.fst _ _ = π ∣_ U' := pullback.lift_fst _ _ _
  have e₂ : e ≫ pullback.snd _ _ = (π ⁻¹ᵁ U').ι ≫ Y₁.s := pullback.lift_snd _ _ _
  have hef : IsFinite e := by
    let κ : pullback (U'.ι ≫ Y.s) (spMap b) ⟶ pullback Y.s (spMap b) :=
      pullback.lift (pullback.fst _ _ ≫ U'.ι) (pullback.snd _ _) (by rw [Category.assoc]; exact pullback.condition)
    have k₁ : κ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ U'.ι := pullback.lift_fst _ _ _
    have k₂ : κ ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _
    have Q : IsPullback (pullback.fst (U'.ι ≫ Y.s) (spMap b)) κ U'.ι (pullback.fst Y.s (spMap b)) :=
      IsPullback.of_bot (by rw [k₂]; exact IsPullback.of_hasPullback _ _) k₁.symm (IsPullback.of_hasPullback _ _)
    have Q' : IsPullback e (π ⁻¹ᵁ U').ι κ π' := by
      refine IsPullback.of_right (by rw [e₁, hπ₁]; exact isPullback_morphismRestrict π U') ?_ Q
      apply pullback.hom_ext
      · rw [Category.assoc, k₁, ← Category.assoc, e₁, Category.assoc, hπ₁, morphismRestrict_ι]
      · rw [Category.assoc, k₂, e₂, Category.assoc, hπ₂]
    exact MorphismProperty.of_isPullback Q'.flip hfin
  refine ⟨e, by rw [← Category.assoc, e₁, morphismRestrict_ι], e₂, hef, ?_⟩

  have hjs : jU ≫ U'.ι ≫ Y.s = pullback.snd _ _ ≫ spMap β := by rw [← Category.assoc, ejU, Y.j_s]
  let sF := pullback.snd (Xo l).s (spMap (IntermediateField.inclusion c.le).toRingHom)
  let j : pullback sF (spMap inc) ⟶ pullback (U'.ι ≫ Y.s) (spMap b) :=
    pullback.lift (pullback.fst _ _ ≫ jU) (pullback.snd _ _ ≫ spMap β₁)
      (by rw [Category.assoc, hjs, ← Category.assoc, pullback.condition, Category.assoc, Category.assoc, hinc''])
  have j₁ : j ≫ pullback.fst _ _ = pullback.fst _ _ ≫ jU := pullback.lift_fst _ _ _
  have j₂ : j ≫ pullback.snd _ _ = pullback.snd _ _ ≫ spMap β₁ := pullback.lift_snd _ _ _
  have J : IsPullback j (pullback.fst sF (spMap inc)) (pullback.fst (U'.ι ≫ Y.s) (spMap b)) jU :=
    IsPullback.of_right (by rw [j₂, hjs]; exact (IsPullback.of_hasPullback sF (spMap inc)).flip.paste_horiz R) j₁
      (IsPullback.of_hasPullback _ _).flip
  obtain ⟨q₁, q₂, q₃, q₄⟩ := densePart_of_isPullback J (pullback.fst (U'.ι ≫ Y.s) (spMap b)).isOpenMap
  have := isNormalScheme_of_smooth (pullback.fst (U'.ι ≫ Y.s) (spMap b))
  have : IsLocallyNoetherian (pullback (U'.ι ≫ Y.s) (spMap b)) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.fst (U'.ι ≫ Y.s) (spMap b))

  obtain ⟨mm, hmm⟩ := LevelCover.sab_comp Y₁.m mu hj
  obtain ⟨ν, hν⟩ := LevelCover.sab_cancel Y.m mm r rfl
  have lev : LevComp Y₁.oF Y.oF r ν :=
    ⟨fun a => LevelCover.sec_cancel ν Y.m _ _ (by rw [hν, hmm]; exact hl₁ a),
      fun a => LevelCover.sec_cancel ν Y.m _ _ (by rw [hν, hmm]; exact hl₂ a)⟩
  have : IsReduced ((Xo l₁).XF c₁) := by
    have := isIso_stalkMap_of_flat_of_surjectiveOnStalks jU₁
    have := IsNormalScheme.of_isIso_stalkMap jU₁
    exact IsNormalScheme.isReduced
  obtain ⟨t₁, t₂⟩ := levelMap_etale hL hL₂ hL₃ Xo hN ⟨by rw [hM], hMb.le, by rw [hA]; exact Nat.dvd_lcm_left _ _⟩
    c c₁ hc Y.oF Y.m0 Y₁.oF Y₁.m0 r ν lev hr
  let e₀ : (Xo l₁).XF c₁ ⟶ pullback sF (spMap inc) := pullback.lift r _ hr
  have f₁ : e₀ ≫ pullback.fst _ _ = r := pullback.lift_fst _ _ _
  have f₂ : e₀ ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _
  have hsq : jU₁ ≫ e = e₀ ≫ j := by
    apply pullback.hom_ext
    · rw [Category.assoc, e₁, Category.assoc, j₁, ← Category.assoc, f₁, ← cancel_mono U'.ι, Category.assoc,
        morphismRestrict_ι, ← Category.assoc, ejU₁, hj, Category.assoc, ejU]
    · rw [Category.assoc, e₂, Category.assoc, j₂, ← Category.assoc, ejU₁, Y₁.j_s, ← Category.assoc, f₂]

  obtain ⟨v, A', hA', hAv⟩ := Nat.exists_eq_pow_mul_and_not_dvd l₁.A_pos.ne' n hn.ne_one
  have hco : A'.Coprime (l₁.A / l.A) := by
    have hd : l₁.A / l.A ∣ n ^ ε := by
      rw [← hNe, hA]
      refine Nat.dvd_of_mul_dvd_mul_left l.A_pos ?_
      rw [Nat.mul_div_cancel' (Nat.dvd_lcm_left _ _)]
      exact Nat.lcm_dvd_mul _ _
    exact (((Nat.Prime.coprime_iff_not_dvd hn).2 hA').symm.pow_right ε).coprime_dvd_right hd
  have hpow : ∀ (k : ℕ) a, Y₁.oF.etaA (k • a) = Y₁.oF.etaA a ^ k := by
    intro k a
    induction k with
    | zero =>
      have h0 := Y₁.oF.etaA_ker 0
      rw [smul_zero] at h0
      rw [zero_smul, pow_zero, h0]
    | succ k ih => rw [succ_nsmul, Y₁.oF.etaA_add, ih, pow_succ]
  have := D.fin
  have := D.proj
  have : Module.Finite ℤ D.La := Module.Finite.trans (𝓞 E) D.La
  have : Module.Flat ℤ D.La := Module.Flat.trans ℤ (𝓞 E) D.La
  have hbase : (e₀ ≫ j) ≫ pullback.fst _ _ ≫ U'.ι = r ≫ Y.j := by
    rw [Category.assoc, ← Category.assoc j, j₁, Category.assoc, ejU, ← Category.assoc, f₁]
  have hprop : IsProper (pullback.snd Y.t.G.hom (pullback.fst (U'.ι ≫ Y.s) (spMap b) ≫ U'.ι)) := by
    have hp := (IsPullback.of_hasPullback (Y.t.G.hom ∣_ U') (pullback.fst (U'.ι ≫ Y.s) (spMap b))).paste_horiz
      (isPullback_morphismRestrict Y.t.G.hom U').flip
    rw [← hp.isoPullback_inv_snd]
    infer_instance
  have hunit : IsUnit ((n ^ v : ℕ) : Γ(pullback (U'.ι ≫ Y.s) (spMap b), ⊤)) := by
    have h := (hu.pow v).map ((pullback.snd (U'.ι ≫ Y.s) (spMap b) ≫ spMap b).appTop.hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of O)).inv.hom)
    rwa [← Nat.cast_pow, map_natCast] at h
  obtain ⟨Z, p, i, z₁, z₂, z₃, z₄⟩ := exists_torsion_cover Y.t.G Y.t.semi Y₁.oF.t.G
    (pullback.fst (U'.ι ≫ Y.s) (spMap b) ≫ U'.ι) (e₀ ≫ j) mm.φ (by rw [hbase]; exact mm.cart) hprop (n ^ v) hunit
    D.La (fun a => Y₁.oF.etaA (A' • a)) (fun a a' => by rw [smul_add, Y₁.oF.etaA_add])
    (fun a => by rw [← hpow, smul_smul, ← hAv, Y₁.oF.etaA_ker])
  have hi : Mono i := by
    refine mono_of_points i p e₀ j z₃ fun k _ y y' hy => ?_
    have h₀ : y ≫ e₀ = y' ≫ e₀ := by
      rw [← cancel_mono j, Category.assoc, Category.assoc, ← z₃, ← Category.assoc, hy, Category.assoc]
    have h₁ : y ≫ r = y' ≫ r := by rw [← f₁, ← Category.assoc, h₀, Category.assoc]
    refine points_eq (Xo l₁) c₁ Y₁.oF Y₁.m0 mm y y' (by rw [← Category.assoc, h₁, Category.assoc])
      (by rw [← f₂, ← Category.assoc, h₀, Category.assoc]) hco (fun a => ?_) (fun a => ?_) (fun a => ?_)
    · have h := hl₁ a
      rw [hM, Nat.div_self (lt_of_lt_of_le (by norm_num) l.three_le), pow_one] at h
      rw [hmm, h, ← Category.assoc, h₁, Category.assoc]
    · rw [← hpow]
      exact z₄ _ y y' hy a
    · rw [hmm, hl₂ a, ← Category.assoc, h₁, Category.assoc]
  exact GlobalTheory.etale_and_surjective_of_densePart_mono_finiteEtale _ _ _ _ Z j jU₁ e e₀ p i (IsNormalScheme.pred _) (IsNormalScheme.pred _) q₁ q₂ q₃ q₄
    p₁ p₂ p₃ p₄ hef hsq z₁ z₂ z₃ t₂ t₁ hi
end GlobalTheory.AbelianLocusCover
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
noncomputable section
namespace GlobalTheory.AbelianLocusMap
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
theorem exists_finite_map : Out.Laws → Out.Laws2 → Out.Laws3 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (Xo : ∀ l : Level H, Moduli D l) (n N : ℕ) (T : Top Xo n N), ToroidalLevelCompatibility (H := H) (D := D) → ∀ (l₀ : Level H) (B : BaseModel T l₀) (l : Level H) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model (Xo l) c β) (b : RZ H n N →+* O) (U : Y.X.Opens), 0 < n → (∃ e, N ∣ n ^ e) → l₀.Dvd l → N ∣ l.A → (n * l₀.M : O) ∈ Set.range (Units.val : Oˣ → O) → IsDedFrac β → IsInc (RZ H n N).subtype (c.F.val.toRingHom.comp β) b → Raises B Y → (U : Set Y.X) = abLocus Y.t.G → ∃ (f : U.toScheme ⟶ T.MM) (hf : f ≫ T.sM = (U.ι ≫ Y.s) ≫ spMap b) (tU : SAB H U.toScheme) (m₁ : SABMap tU Y.t U.ι) (m₂ : SABMap tU T.tM f), IsFinite (pullback.lift f _ hf) ∧ ∀ (x : D.La) (j' : (Xo l).XF c ⟶ U.toScheme) (y : (Xo l).XF c ⟶ tU.G.left), j' ≫ U.ι = Y.j → y ≫ m₁.φ = (Y.oF.etaA x ^ (l.A / N)).left ≫ Y.m.φ → y ≫ m₂.φ = j' ≫ f ≫ (T.lev x).left := by
  intro L₁ L₂ L₃ E _ _ _ H D Xo n N T hN l₀ B l c O _ β Y b U _ _ hd hNA _ hβ hb hR hU
  obtain ⟨g, hg, mu, r', hfin, hj, hlevel⟩ := exists_map_top L₁ L₂ L₃ hN B Y b hd hNA hβ hb hR
  have hUeq : U = g ⁻¹ᵁ T.U := by
    apply TopologicalSpace.Opens.ext
    rw [hU]
    ext x
    show x ∈ abLocus Y.t.G ↔ g x ∈ (T.U : Set T.Z)
    rw [T.U_eq]
    exact (abLocus_pullback abLocusOne T.t.semi mu.cart.1 x).symm
  subst hUeq
  have hpb := isPullback_morphismRestrict g T.U
  have hι : (g ∣_ T.U) ≫ T.U.ι = (g ⁻¹ᵁ T.U).ι ≫ g := morphismRestrict_ι g T.U
  have hf : ((g ∣_ T.U) ≫ T.u) ≫ T.sM = ((g ⁻¹ᵁ T.U).ι ≫ Y.s) ≫ spMap b := by
    simp only [Category.assoc]
    rw [T.u_over, ← Category.assoc (g ∣_ T.U), hι, Category.assoc, hg]
  have w₁ : (g ∣_ T.U) ≫ T.U.ι ≫ T.s = ((g ⁻¹ᵁ T.U).ι ≫ Y.s) ≫ spMap b := by
    rw [← Category.assoc (g ∣_ T.U), hι]
    simp only [Category.assoc]
    rw [hg]
  have h₁ := isFinite_lift_restrict hpb Y.s T.s (spMap b) hg w₁ hfin
  have w₂ : T.u ≫ T.sM = (T.U.ι ≫ T.s) ≫ 𝟙 _ := by rw [Category.comp_id, T.u_over]
  have h₂ : IsFinite (pullback.lift T.u (T.U.ι ≫ T.s) w₂) := by
    have e : pullback.lift T.u (T.U.ι ≫ T.s) w₂ = T.u ≫ inv (pullback.fst T.sM (𝟙 _)) := by
      rw [IsIso.eq_comp_inv, pullback.lift_fst]
    rw [e]
    have _ := T.u_fin
    infer_instance
  have hfinal := isFinite_lift_comp (g ∣_ T.U) T.u ((g ⁻¹ᵁ T.U).ι ≫ Y.s) (T.U.ι ≫ T.s) T.sM (spMap b) (𝟙 _)
    (spMap b) (Category.comp_id _) w₁ w₂ hf h₁ h₂
  have hcp : Out.CubePullSt := by
    first
    | exact L₁.cubePull
    | exact L₂.cubePull
    | exact L₃.cubePull
  have key : ∃ tU : SAB H (g ⁻¹ᵁ T.U).toScheme, Nonempty (SABMap tU Y.t (g ⁻¹ᵁ T.U).ι) := by
    obtain ⟨_, _, _, _, _, m, -⟩ := sabPull hcp (g ⁻¹ᵁ T.U).ι Y.t
    exact ⟨_, ⟨m⟩⟩
  obtain ⟨tU, ⟨m₁⟩⟩ := key
  obtain ⟨n₁, hn₁⟩ := GlobalTheory.LevelCover.sab_comp m₁ mu rfl
  obtain ⟨m', hm'⟩ := GlobalTheory.LevelCover.sab_cancel T.mU n₁ (g ∣_ T.U) hι
  obtain ⟨m₂, hm₂⟩ := GlobalTheory.LevelCover.sab_comp m' T.mM rfl
  refine ⟨(g ∣_ T.U) ≫ T.u, hf, tU, m₁, m₂, hfinal, ?_⟩
  intro x j' y hj' hy
  have hKmem : ∀ z ∈ RZ H n N, z ∈ KA B.l₁ := by
    intro z hz
    have hrt : H.rt0 ∈ KA B.l₁ := IntermediateField.subset_adjoin ℚ _ (by simp)
    have hze : zeta N ∈ KA B.l₁ := by
      have e : zeta N = zeta B.l₁.A := by rw [B.A_eq]
      rw [e]
      exact IntermediateField.subset_adjoin ℚ _ (by simp)
    have h2 : (2 : ℂ) ∈ KA B.l₁ := by simp
    refine (Subring.closure_le (t := (KA B.l₁).toSubalgebra.toSubring)).2 ?_ hz
    intro w hw
    rcases hw with h | h | h
    · rw [h]
      show (1 + H.rt0) / 2 ∈ KA B.l₁
      exact div_mem (add_mem (one_mem _) hrt) h2
    · rw [h]
      show (n : ℂ)⁻¹ ∈ KA B.l₁
      exact inv_mem (natCast_mem _ n)
    · rw [Set.mem_singleton_iff.1 h]
      show zeta N ∈ KA B.l₁
      exact hze
  let β' : RZ H n N →+* KA B.l₁ := (RZ H n N).subtype.codRestrict (KA B.l₁) (fun z => hKmem z z.2)
  obtain ⟨W, fW, hW, -, -, hfa, -⟩ := T.fin B.l₁ B.A_eq β' (fun _ => rfl)
  have hrange : Set.range (T.a B.l₁ B.A_eq) ⊆ Set.range T.U.ι := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι, T.U_eq, ← hfa]
    have h1 : W.ι (fW z) ∈ Set.range W.ι := ⟨_, rfl⟩
    rw [Scheme.Opens.range_ι, hW] at h1
    exact h1
  let a' := IsOpenImmersion.lift T.U.ι (T.a B.l₁ B.A_eq) hrange
  have ha' : a' ≫ T.U.ι = T.a B.l₁ B.A_eq := IsOpenImmersion.lift_fac _ _ _
  have hsec : ∀ {S : Scheme.{0}} {G : Over S} (z : 𝟙_ (Over S) ⟶ G), z.left ≫ G.hom = 𝟙 S :=
    fun z => Over.w z
  have hy'w : (((Xo B.l₁).univ.etaA x).left ≫ (T.m B.l₁ B.A_eq).φ) ≫ T.t.G.hom = a' ≫ T.U.ι := by
    rw [ha', Category.assoc, (T.m B.l₁ B.A_eq).cart.1.w, ← Category.assoc, hsec]
    exact Category.id_comp _
  let y' := T.mU.cart.1.lift _ _ hy'w
  have hy'1 : y' ≫ T.mU.φ = ((Xo B.l₁).univ.etaA x).left ≫ (T.m B.l₁ B.A_eq).φ :=
    T.mU.cart.1.lift_fst _ _ _
  have hy'2 : y' ≫ T.tU.G.hom = a' := T.mU.cart.1.lift_snd _ _ _
  have hlev := T.lev_eq B.l₁ B.A_eq a' x y' ha' hy'1
  have hYj : Y.j = Y.jQ ≫ pullback.fst _ _ := rfl
  have hyj : y ≫ tU.G.hom = j' := by
    rw [← cancel_mono (g ⁻¹ᵁ T.U).ι, Category.assoc, ← m₁.cart.1.w, ← Category.assoc y, hy, hj', hYj,
      Category.assoc, Y.m.cart.1.w, ← Category.assoc (Y.oF.etaA x ^ (l.A / N)).left, hsec]
    exact Category.id_comp _
  have hja : j' ≫ (g ∣_ T.U) = r' ≫ a' := by
    rw [← cancel_mono T.U.ι, Category.assoc, hι, ← Category.assoc j', hj', hj, Category.assoc, ha']
  have hym : y ≫ m'.φ = r' ≫ y' := by
    apply T.mU.cart.1.hom_ext
    · rw [Category.assoc, hm', hn₁, ← Category.assoc y, hy, Category.assoc, hlevel x, Category.assoc r', hy'1]
    · rw [Category.assoc, m'.cart.1.w, ← Category.assoc y, hyj, hja, Category.assoc r', hy'2]
  rw [hm₂, ← Category.assoc y, hym, Category.assoc r', hlev]
  simp only [Category.assoc]
  rw [← Category.assoc j', hja, Category.assoc]
end GlobalTheory.AbelianLocusMap
end
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
namespace GlobalTheory.SiegelComparison
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {D : Datum H} {l : Level H} {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
theorem siegelCompare : Out.Laws → Out.Laws2 → Out.Laws3 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (Xo : ∀ l : Level H, Moduli D l) (n N : ℕ) (T : Top Xo n N), ToroidalLevelCompatibility (H := H) (D := D) → ∀ p : ℕ, p.Prime → p ≠ n → n.Prime → (∃ e, N = n ^ e) → ∃ Ag : SiegelFamily (Module.finrank ℚ E / 2 * (D.p + D.q)) p N, ∀ (W : ValuationSubring ℂ) (l₀ : Level H) (B : BaseModel T l₀) (l l₁ : Level H) (c : Coeff l) (c₁ : Coeff l₁) (Y : Model (Xo l) c (c.V W).subtype) (Y₁ : Model (Xo l₁) c₁ (c₁.V W).subtype) (b : c.V W →+* c₁.V W) (z : ZP p N →+* c₁.V W) (π : Y₁.X ⟶ Y.X), (p : ℂ) ∈ W.nonunits → IsPrimeToPart l₀ l p → n.Coprime l.M → IsIncl b → (∀ x, (((z x : c₁.V W) : c₁.F) : ℂ) = (x : ℂ)) → l₁.M = l.M → l₁.Mb = l.Mb → l₁.A = Nat.lcm l.A N → c₁.F = c.F ⊔ IntermediateField.adjoin ℚ {zeta N} → Raises B Y → Raises B Y₁ → IsTransition Y Y₁ b π → SiegelCompare Y Y₁ b π Ag z := by
  intro L₁ L₂ L₃ E _ _ _ H D Xo n N T hN₁ p hp hpn hn ⟨e, hN⟩
  obtain ⟨Ag, bas, hbas, hs⟩ := T.sieg p hp hpn
  refine ⟨Ag, fun W l₀ B l l₁ c c₁ Y Y₁ b z π hW hl₀ _ hb hz hM hMb hA hF hR hR₁ htr U U₁ hU hU₁ => ?_⟩
  have hnp : n.Coprime p := (Nat.coprime_primes hn hp).2 hpn.symm
  have hNp : N.Coprime p := hN ▸ hnp.pow_left e
  have hN0 : 0 < N := hN ▸ pow_pos hn.pos e
  obtain ⟨ded, unit, -⟩ := (CoeffRings.coeff_isDedFrac E H l c).2.2.2 p W hp hW
  obtain ⟨ded₁, unit₁, rz₁⟩ := (CoeffRings.coeff_isDedFrac E H l₁ c₁).2.2.2 p W hp hW
  refine ⟨?_, ?_⟩
  · have ab : AbOpen Y.t.G := by
      obtain ⟨_, r, ν, -, -, ⟨a⟩⟩ := hR
      exact (good_pullback L₃.gtBaseChange E H _ _ B.C.t Y.t a.π a.mu B.good).1
    refine AbelianLocusCover.abelianLocus_finite_etale L₁ L₂ L₃ E H D Xo hN₁ l c _ _ Y l₁ c₁ _ _ Y₁ b π N ded ded₁ hb
      (etale_coeff_adjoin_zeta E H l l₁ c c₁ p N W hp hW hNp hN0 hF b hb) ⟨n, e, hn, unit n hnp, hN⟩ hM hMb hA
      (hF ▸ le_sup_left) (fun x => ?_) ab htr U U₁ hU hU₁
    have := c₁.fin
    have := ded.2.1
    obtain ⟨m, y, hm, h⟩ := exists_int_mul_mem (c₁.V W) x
    exact ⟨y, m, Int.cast_ne_zero.2 hm, by rw [map_intCast, map_intCast]; exact h⟩
  obtain ⟨hd, hcop, -⟩ := (primeToPart_spec E H p hp).2.1 l l₀ hl₀
  obtain ⟨b', hb'⟩ := rz₁ n N hnp hN0
    (hF ▸ (le_sup_right : _ ≤ c.F ⊔ IntermediateField.adjoin ℚ {zeta N}) (IntermediateField.mem_adjoin_simple_self ℚ _))
  obtain ⟨f, hf, tU, m₁, m₂, hfin, hlev⟩ := AbelianLocusMap.exists_finite_map L₁ L₂ L₃ E H D Xo n N T hN₁ l₀ B l₁ c₁ _ _
    Y₁ b' U₁ hn.pos ⟨e, hN ▸ dvd_rfl⟩ ⟨hM ▸ hd.1, hMb ▸ hd.2.1, hA ▸ hd.2.2.trans (Nat.dvd_lcm_left _ _)⟩
    (hA ▸ Nat.dvd_lcm_right _ _) (by
      have := unit₁ (n * l₀.M) (Nat.Coprime.mul_left hnp hcop)
      rw [Nat.cast_mul] at this
      exact this) ded₁ hb' hR₁ hU₁
  obtain ⟨f', hf₁, hf₂, hfin⟩ : ∃ f' : U₁.toScheme ⟶ pullback T.sM (spMap b'),
      f' ≫ pullback.fst _ _ = f ∧ f' ≫ pullback.snd _ _ = U₁.ι ≫ Y₁.s ∧ IsFinite f' :=
    ⟨_, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _, hfin⟩
  obtain ⟨tT, ⟨mT⟩⟩ := exists_pull L₃.cubePull (pullback.fst T.sM (spMap b')) T.tM
  choose levT hlevT using fun x => exists_section mT _ (comp_section (pullback.fst T.sM (spMap b')) (T.lev x))
  choose lev' hlev' using fun x => exists_section m₂ _ (comp_section f (T.lev x))
  obtain ⟨ν', hν'⟩ := exists_cancel mT m₂ f' hf₁
  obtain ⟨w, hw, w₁, w₂⟩ := hs _ (c₁.F.val.toRingHom.comp (c₁.V W).subtype) z b'
    (Subtype.val_injective.comp Subtype.val_injective) hz hb' _ _ _ tT mT levT (IsPullback.of_hasPullback _ _) hlevT
  have hw' : w ≫ pullback.snd _ _ = pullback.snd T.sM (spMap b') := by
    obtain ⟨_, _, _, -, -, -, -, h, -⟩ := hw
    exact h
  have hd := GlobalTheory.SiegelDataPull.siegData_pull E H D _ _ _ _ f' tT tU ν' levT lev' _ p N Ag z bas w (fun x =>
    eq_comp_section mT f' _ _ _ (hlevT x)
      (((Category.assoc _ _ _).trans (congrArg ((lev' x).left ≫ ·) hν')).trans ((hlev' x).trans
        ((congrArg (· ≫ (T.lev x).left) hf₁.symm).trans (Category.assoc _ _ _))))
      (section_comp ν' _)) hw
  rw [hf₂, SiegData, Category.assoc U₁.ι] at hd
  obtain ⟨o, φ, φ₂, o₁, o₂, o₃, o₄, o₅, o₆⟩ := hd
  obtain ⟨q, q₁, q₂⟩ := exists_square m₁
  refine ⟨bas, f' ≫ w, o, φ ≫ m₁.φ, φ₂ ≫ q, hbas, (o₁.comp m₁.cart).congr (Category.id_comp _) rfl, ⟨?_, ?_⟩,
    LBIso.trans o.isLB (pull_isLB (DVR.linComb_isLB _ tU.PP.isLB _ _) _) (pull_isLB (DVR.linComb_isLB _ Y₁.t.PP.isLB _ _) _)
      o₃ (q₂ _ φ₂), fun u j' hj' => ?_, o₅, o₆, inferInstance, fun hM' => ?_⟩
  · rw [Category.assoc, q₁.1, reassoc_of% o₂.1]
  · rw [Category.assoc, q₁.2, reassoc_of% o₂.2]
  · obtain ⟨ν₀, hν₀⟩ := exists_cancel m₁ Y₁.m j' hj'
    have a₁ : ((Y₁.oF.etaA (bas u) ^ (l₁.A / N)).left ≫ ν₀.φ) ≫ m₁.φ =
        (Y₁.oF.etaA (bas u) ^ (l₁.A / N)).left ≫ Y₁.m.φ :=
      (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hν₀)
    have a₂ := eq_comp_section m₂ j' _ _ _ (hlev' (bas u)) (hlev (bas u) j' _ hj' a₁) (section_comp ν₀ _)
    refine Eq.trans ?_ a₁
    rw [a₂, ← o₄]
    exact ((Category.assoc _ _ _).trans (congrArg (j' ≫ ·) (Category.assoc _ _ _))).symm
  · have : Module.Free ℤ D.La := Module.Free.of_equiv bas
    have : Module.Finite ℤ D.La := Module.Finite.equiv bas
    have := Ag.qc
    have : Smooth Ag.s := @SmoothOfRelativeDimension.smooth _ _ _ Ag.s Ag.smooth
    have : LocallyOfFiniteType (pullback.snd T.sM (spMap b')) := by rw [← hw']; infer_instance
    have : QuasiCompact (pullback.snd T.sM (spMap b')) := by rw [← hw']; infer_instance
    have hc : l.M'.Coprime p := ((Nat.Prime.coprime_iff_not_dvd hp).2 hM').symm
    have hc' : (l₁.M * l₁.A).Coprime p := by
      rw [hM, hA]
      exact Nat.Coprime.mul_left (hc.coprime_dvd_left (Nat.dvd_lcm_left _ _))
        ((Nat.Coprime.mul_left (hc.coprime_dvd_left (Nat.dvd_lcm_right _ _)) hNp).coprime_dvd_left
          (Nat.lcm_dvd_mul _ _))
    obtain ⟨XX, u, i, V, t, m, η', ηA', a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, b₁, b₂, b₃⟩ :=
      exists_levelImage L₁ L₂ L₃ Y₁ ded₁ U₁ hU₁ (unit₁ _ hc') (pullback.snd T.sM (spMap b')) tT
        (MorphismProperty.of_isPullback (P := @IsProper) mT.cart.1 T.MM_ab) f' hf₂ tU m₁ ν'
    exact ⟨XX, u, i ≫ w, V, t, tU, m₁, m, η', ηA', by rw [reassoc_of% a₁], a₂, a₃, a₄, a₅, a₆, a₇, a₈,
      by rw [Category.assoc, hw']; exact a₉, inferInstance,
      MorphismProperty.comp_mem @FormallyUnramified _ _ b₂ w₂, b₃⟩
end GlobalTheory.SiegelComparison
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.cm_models_siegel_family_comparison : Out.Laws → Out.Laws2 → Out.Laws3 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (Xo : ∀ l : Level H, Moduli D l) (n N : ℕ) (T : Top Xo n N), ToroidalLevelCompatibility (H := H) (D := D) → ∀ p : ℕ, p.Prime → p ≠ n → n.Prime → (∃ e, N = n ^ e) → ∃ Ag : SiegelFamily (Module.finrank ℚ E / 2 * (D.p + D.q)) p N, ∀ (W : ValuationSubring ℂ) (l₀ : Level H) (B : BaseModel T l₀) (l l₁ : Level H) (c : Coeff l) (c₁ : Coeff l₁) (Y : Model (Xo l) c (c.V W).subtype) (Y₁ : Model (Xo l₁) c₁ (c₁.V W).subtype) (b : c.V W →+* c₁.V W) (z : ZP p N →+* c₁.V W) (π : Y₁.X ⟶ Y.X), (p : ℂ) ∈ W.nonunits → IsPrimeToPart l₀ l p → n.Coprime l.M → IsIncl b → (∀ x, (((z x : c₁.V W) : c₁.F) : ℂ) = (x : ℂ)) → l₁.M = l.M → l₁.Mb = l.Mb → l₁.A = Nat.lcm l.A N → c₁.F = c.F ⊔ IntermediateField.adjoin ℚ {zeta N} → Raises B Y → Raises B Y₁ → IsTransition Y Y₁ b π → SiegelCompare Y Y₁ b π Ag z := by
  first | exact @GlobalTheory.SiegelComparison.siegelCompare | exact GlobalTheory.SiegelComparison.siegelCompare | (intros; apply GlobalTheory.SiegelComparison.siegelCompare <;> assumption)
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
namespace GlobalTheory.RaisedTransition
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
theorem exists_isTransition : (∀ (T K : Type) [CommRing T] [IsDomain T] [IsDiscreteValuationRing T] [Field K] [Algebra T K] [IsFractionRing T K] (G G' : Over (Sp T)) [GrpObj G] [GrpObj G'], IsSemiAbelian G → IsSemiAbelian G' → ∀ f : (Over.pullback (spMap (algebraMap T K))).obj G ⟶ (Over.pullback (spMap (algebraMap T K))).obj G', IsMonHom f → ∃! F : G ⟶ G', IsMonHom F ∧ (Over.pullback (spMap (algebraMap T K))).map F = f) → Out.Laws → Out.Laws2 → Out.Laws3 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (Xo : ∀ l : Level H, Moduli D l) (n N : ℕ) (T : Top Xo n N), ToroidalLevelCompatibility (H := H) (D := D) → ∀ (l₀ l₀' : Level H) (B : BaseModel T l₀) (B' : BaseModel T l₀') (l : Level H) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model (Xo l) c β) (l₂ : Level H) (c₂ : Coeff l₂) (O₂ : Type) [CommRing O₂] (β₂ : O₂ →+* c₂.F) (Y₂ : Model (Xo l₂) c₂ β₂) (b : O →+* O₂), 0 < n → (∃ e, N ∣ n ^ e) → l₀.Dvd l₀' → l₀.Dvd l → l₀'.Dvd l₂ → l.Dvd l₂ → c.F ≤ c₂.F → IsDedFrac β → IsDedFrac β₂ → IsInc (c.F.val.toRingHom.comp β) (c₂.F.val.toRingHom.comp β₂) b → Raises B Y → Raises B' Y₂ → ∃ π : Y₂.X ⟶ Y.X, IsTransition Y Y₂ b π := by
  intro hext L₁ L₂ L₃ E _ _ _ H D Xo n N T hN l₀ l₀' B B' l c O _ β Y l₂ c₂ O₂ _ β₂ Y₂ b hn hNe d₀ d₁ d₂ d hc hβ hβ₂ hb
    hR hR₂
  obtain ⟨b₁, r₁, ν₁, hb₁, hl₁, ⟨a₁⟩⟩ := hR
  obtain ⟨b₂, r₂, ν₂, hb₂, hl₂, ⟨a₂⟩⟩ := hR₂
  obtain ⟨b₀, r₀, ν₀, hb₀, hl₀, ⟨a₀⟩⟩ := GlobalTheory.T.deeper_level_base_model_finite_over_shallower hext L₁ L₂ L₃ E H D Xo n N T hN l₀ l₀' B B' hn hNe d₀
  obtain ⟨k, r, ν, hr, hk, hl, -⟩ :=
    GlobalTheory.LevelMapField.exists_levelMap L₁ L₂ L₃ E H D Xo hN l l₂ c₂ Y₂.oF Y₂.m0 d

  have hkk : k = (IntermediateField.inclusion hc).toRingHom.comp (IntermediateField.inclusion c.le).toRingHom :=
    RingHom.ext fun x => Subtype.ext (hk x)
  obtain ⟨r', hr₁, hr₂⟩ : ∃ r' : (Xo l₂).XF c₂ ⟶ (Xo l).XF c, r' ≫ pullback.fst _ _ = r ∧
      r' ≫ pullback.snd _ _ = pullback.snd _ _ ≫ spMap (IntermediateField.inclusion hc).toRingHom :=
    ⟨pullback.lift r (pullback.snd _ _ ≫ spMap (IntermediateField.inclusion hc).toRingHom)
      (by rw [hr, hkk, spMap_comp, Category.assoc]), pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  obtain ⟨ν', hν'⟩ := LevelCover.sab_cancel Y.m0.toSABMap ν r' hr₁
  have hl' : LevComp Y₂.oF Y.oF r' ν' :=
    ⟨fun x => LevelCover.sec_cancel ν' Y.m0.toSABMap _ _ (by
        rw [hν', hl.1, ← hr₁, Category.assoc]; exact congrArg _ (Y.m0.eta x).symm),
      fun x => LevelCover.sec_cancel ν' Y.m0.toSABMap _ _ (by
        rw [hν', hl.2, ← hr₁, Category.assoc]; exact congrArg _ (Y.m0.etaA x).symm)⟩

  have hbβ : β₂.comp b = (IntermediateField.inclusion hc).toRingHom.comp β :=
    RingHom.ext fun x => Subtype.ext (hb x)
  have hinj : Function.Injective β₂ := by
    letI := β₂.toAlgebra
    have := hβ₂.2.2
    exact IsFractionRing.injective O₂ c₂.F
  have hbb : b₂.comp b₀ = b.comp b₁ := RingHom.ext fun x => hinj (Subtype.ext
    ((hb₂ (b₀ x)).trans ((hb₀ x).trans ((hb (b₁ x)).trans (hb₁ x)).symm)))

  obtain ⟨ν₃, hν₃⟩ := LevelCover.sab_comp ν₂ ν₀ rfl
  obtain ⟨ν₄, hν₄⟩ := LevelCover.sab_comp ν' ν₁ rfl
  obtain ⟨a⟩ : Nonempty ((ofModel Y₂).Above B.C (b.comp b₁) (r₂ ≫ r₀) ν₃) := by
    rw [← hbb]
    exact ⟨(GlobalTheory.Models.above_comp E H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B.C B'.C (ofModel Y₂) b₀ b₂ r₀ ν₀ r₂ ν₂ ν₃
      a₀ a₂ hν₃).choose⟩

  have hred : IsReduced ((Xo l₂).XF c₂) := by
    have := (Xo l₂).smooth
    have : Smooth (Xo l₂).s := SmoothOfRelativeDimension.smooth D.dim _
    exact (GlobalTheory.isReduced_isNormalScheme_isLocallyNoetherian_of_smooth_over_field c₂.F _ (pullback.snd _ _)
      inferInstance).1
  have hover : (r₂ ≫ r₀) ≫ (Xo l₀).s = (r' ≫ r₁) ≫ (Xo l₀).s := by
    have hS : 0 < n * l₀.M := Nat.mul_pos hn (lt_of_lt_of_le (by norm_num) l₀.three_le)
    have := mono_spMap_of_isDedFrac (isDedFrac_of_isInc l₀ _ 1 hS B.A_one rfl _ B.β_inc)
    have q₁ : (r₂ ≫ r₀) ≫ B.C.j ≫ B.C.s = pullback.snd _ _ ≫ spMap β₂ ≫ spMap (b.comp b₁) := by
      rw [← Category.assoc, ← a.j_comm, Category.assoc, a.π_over, ← Category.assoc, j_over, Category.assoc]
    have q₂ : r₁ ≫ B.C.j ≫ B.C.s = pullback.snd _ _ ≫ spMap β ≫ spMap b₁ := by
      rw [← Category.assoc, ← a₁.j_comm, Category.assoc, a₁.π_over, ← Category.assoc, j_over, Category.assoc]
    rw [← cancel_mono (spMap B.β), Category.assoc, ← j_over B.C, q₁, Category.assoc, ← j_over B.C, Category.assoc, q₂,
      reassoc_of% hr₂, spMap_comp, ← Category.assoc (spMap β₂), ← spMap_comp, hbβ, spMap_comp, Category.assoc]
  obtain ⟨e₁, e₂⟩ := GlobalTheory.LevUniq.map_to_univ_unique L₁ L₂ L₃ E H D l₀ l₂ (Xo l₀) _ _ _ _ Y₂.oF _ _ ν₃ ν₄ hred hover
    (levComp_trans d₀ d₂ hl₂ hl₀ ν₃ hν₃) (levComp_trans d₁ d hl' hl₁ ν₄ hν₄)
  obtain ⟨h, mu, hh, -, -, hj, hφ, hf⟩ := GlobalTheory.Models.Cpt.Above.exists_lift E H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    B.C (ofModel Y) (ofModel Y₂) b₁ b (IntermediateField.inclusion hc).toRingHom r₁ ν₁ a₁ r' ν' a.π a.mu a.π_over
    hβ₂ hbβ hr₂ (by rw [a.j_comm, e₁, Category.assoc]) (by rw [a.φ_comm, e₂, hν₄, Category.assoc])
  have hφ' : Y₂.m.φ ≫ mu.φ = ν'.φ ≫ Y.m.φ := hφ
  refine ⟨h, pullback.lift h Y₂.s hh, mu, r', pullback.lift_fst _ _ _, pullback.lift_snd _ _ _, hf a.fin, hj,
    fun x => ?_, fun x => ?_⟩
  · exact (congrArg (_ ≫ ·) hφ').trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ Y.m.φ) (hl'.1 x)).trans (Category.assoc _ _ _)))
  · exact (congrArg (_ ≫ ·) hφ').trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ Y.m.φ) (hl'.2 x)).trans (Category.assoc _ _ _)))
end GlobalTheory.RaisedTransition
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.exists_transition_map_raised_models : (∀ (T K : Type) [CommRing T] [IsDomain T] [IsDiscreteValuationRing T] [Field K] [Algebra T K] [IsFractionRing T K] (G G' : Over (Sp T)) [GrpObj G] [GrpObj G'], IsSemiAbelian G → IsSemiAbelian G' → ∀ f : (Over.pullback (spMap (algebraMap T K))).obj G ⟶ (Over.pullback (spMap (algebraMap T K))).obj G', IsMonHom f → ∃! F : G ⟶ G', IsMonHom F ∧ (Over.pullback (spMap (algebraMap T K))).map F = f) → Out.Laws → Out.Laws2 → Out.Laws3 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (Xo : ∀ l : Level H, Moduli D l) (n N : ℕ) (T : Top Xo n N), ToroidalLevelCompatibility (H := H) (D := D) → ∀ (l₀ l₀' : Level H) (B : BaseModel T l₀) (B' : BaseModel T l₀') (l : Level H) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model (Xo l) c β) (l₂ : Level H) (c₂ : Coeff l₂) (O₂ : Type) [CommRing O₂] (β₂ : O₂ →+* c₂.F) (Y₂ : Model (Xo l₂) c₂ β₂) (b : O →+* O₂), 0 < n → (∃ e, N ∣ n ^ e) → l₀.Dvd l₀' → l₀.Dvd l → l₀'.Dvd l₂ → l.Dvd l₂ → c.F ≤ c₂.F → IsDedFrac β → IsDedFrac β₂ → IsInc (c.F.val.toRingHom.comp β) (c₂.F.val.toRingHom.comp β₂) b → Raises B Y → Raises B' Y₂ → ∃ π : Y₂.X ⟶ Y.X, IsTransition Y Y₂ b π := by
  first | exact @GlobalTheory.RaisedTransition.exists_isTransition | exact GlobalTheory.RaisedTransition.exists_isTransition | (intros; apply GlobalTheory.RaisedTransition.exists_isTransition <;> assumption)
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
namespace GlobalTheory.LevActs
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {D : Datum H}
theorem levelActs_of_raises : Out.Laws → Out.Laws2 → Out.Laws3 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (Xo : ∀ l : Level H, Moduli D l) (n N : ℕ) (T : Top Xo n N), 1 ≤ D.p + D.q → ∀ (l₀ : Level H) (B : BaseModel T l₀) (l : Level H) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model (Xo l) c β), l₀.Dvd l → IsDedFrac β → Raises B Y → Y.LevelActs := by
  intro hL _ _ E _ _ _ H D Xo n N T hD l₀ B l c O _ β Y hl hβ hR r ν gM gA hr hM _
  obtain ⟨b, r', ν', -, hlev, ⟨a⟩⟩ := hR
  change (ofModel Y).ExtendsAut r ν
  rcases isEmpty_or_nonempty ((Xo l).XF c) with _ | _
  · exact extendsAut_of_isEmpty _ r ν
  have hinj : ∀ x, gM x ∈ l.Mb • (⊤ : Submodule (𝓞 E) D.La) → x ∈ l.Mb • (⊤ : Submodule (𝓞 E) D.La) := by
    intro x hx
    refine mem_of_eta_eq_one Y.oF (Over.OverMorphism.ext ?_)
    rw [← cancel_epi r.hom, ← hM x, ← eta_zero Y.oF, ← hM 0, map_zero, eta_zero, Y.oF.eta_ker _ hx]
  obtain ⟨h, hh⟩ := SimMb.exists_left_inv D l gM hinj
  have hinj₀ : ∀ x, gM x ∈ l₀.Mb • (⊤ : Submodule (𝓞 E) D.La) → x ∈ l₀.Mb • (⊤ : Submodule (𝓞 E) D.La) := by
    intro x hx
    simpa using sub_mem (LevelTwist.map_mem_smul_top h _ hx) (Submodule.smul_mono hl.2.1 le_rfl (hh x))
  obtain ⟨e, ν₀, he, hν₀⟩ := exists_aut hL hD B.A_one (Xo l₀) gM hinj₀
  obtain ⟨n₁, hn₁⟩ := ObjMaps.exists_sab_comp ν' ν
  obtain ⟨n₂, hn₂⟩ := ObjMaps.exists_sab_comp ν₀ ν'
  have hs : (r.hom ≫ r') ≫ (Xo l₀).s = (r' ≫ e.hom) ≫ (Xo l₀).s := by
    have := mono_spMap B.A_one B.β B.β_inc
    have h₁ : (r' ≫ (Xo l₀).s) ≫ spMap B.β = pullback.snd _ _ ≫ spMap β ≫ spMap b := by
      rw [Category.assoc, ← Cpt.openImmersion_comp_structure_eq_generic B.C, ← Category.assoc, ← a.j_comm, Category.assoc, a.π_over,
        ← Category.assoc, Cpt.openImmersion_comp_structure_eq_generic, Category.assoc]
    rw [Category.assoc, Category.assoc, he, ← cancel_mono (spMap B.β), Category.assoc, h₁, ← Category.assoc, hr]
  obtain ⟨k₁, k₂⟩ := map_unique hL B.A_one (Xo l₀) (isReduced_XF _ c) n₁ n₂ hs fun x =>
    ⟨Y.oF.eta (gM x) ^ (l.M / l₀.M), by
      rw [hn₁, ← Category.assoc, ← eta_nsmul, ← map_nsmul, hM, eta_nsmul, Category.assoc, hlev.1, Category.assoc],
      by rw [hn₂, ← Category.assoc, hlev.1, Category.assoc, hν₀, Category.assoc]⟩
  exact extendsAut_up a hβ r ν e ν₀ hr k₁ (hn₁.symm.trans (k₂.trans hn₂)) (B.acts e ν₀ gM he hν₀)
end GlobalTheory.LevActs
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.levelAut_acts_on_raised_model : Out.Laws → Out.Laws2 → Out.Laws3 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (Xo : ∀ l : Level H, Moduli D l) (n N : ℕ) (T : Top Xo n N), 1 ≤ D.p + D.q → ∀ (l₀ : Level H) (B : BaseModel T l₀) (l : Level H) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model (Xo l) c β), l₀.Dvd l → IsDedFrac β → Raises B Y → Y.LevelActs := by
  first | exact @GlobalTheory.LevActs.levelActs_of_raises | exact GlobalTheory.LevActs.levelActs_of_raises | (intros; apply GlobalTheory.LevActs.levelActs_of_raises <;> assumption)
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
noncomputable section
namespace GlobalTheory.RaisedDescends
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
theorem descends_of_raises : Out.Laws → Out.Laws2 → Out.Laws3 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (Xo : ∀ l : Level H, Moduli D l) (n N : ℕ) (T : Top Xo n N), ToroidalLevelCompatibility (H := H) (D := D) → ∀ (l₀ : Level H) (B : BaseModel T l₀) (l : Level H) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model (Xo l) c β), 0 < n → l₀.Dvd l → l.A = 1 → IsDedFrac β → Raises B Y → Y.Descends := by
  intro h1 h2 h3 E _ _ _ H D Xo n N T hN l₀ B l c O _ β Y hn hd hA hβ hR
  obtain ⟨b, r, ν, hb, hlev, ⟨a⟩⟩ := hR
  obtain ⟨k, r₁, ν₁, hr₁, hk, hlev₁, hfin, -⟩ := GlobalTheory.T.exists_finite_etale_surjective_levelMap E H D Xo hN l₀ l hd
  have hS : 0 < n * l₀.M := Nat.mul_pos hn (lt_of_lt_of_le (by norm_num) l₀.three_le)
  have hD₀ : IsDedFrac B.β := isDedFrac_of_isInc l₀ _ 1 hS B.A_one rfl _ B.β_inc
  have hD₁ : IsDedFrac (k.comp B.β) :=
    isDedFrac_of_isInc l _ 1 hS hA rfl _ fun x => (hk (B.β x)).trans (B.β_inc x)
  have hsm : Smooth (Xo l).s := by
    have := (Xo l).smooth
    exact SmoothOfRelativeDimension.smooth D.dim _
  obtain ⟨C', ⟨a'⟩⟩ := GlobalTheory.T.exists_normal_model_above_finite_cover E H _ _ _ _ _ B.β _ _ _ (Xo l).s (Xo l).univ.t (k.comp B.β) B.C (RingHom.id _) k r₁ hr₁ ν₁
    hD₀ hD₁ (RingHom.comp_id _)
    (GlobalTheory.isReduced_isNormalScheme_isLocallyNoetherian_of_smooth_over_field _ _ _ hsm).2.1 hfin
  have hbβ : β.comp b = (IntermediateField.inclusion c.le).toRingHom.comp (k.comp B.β) := by
    refine RingHom.ext fun x => Subtype.ext ?_
    exact (hb x).trans ((hk (B.β x)).trans (B.β_inc x)).symm
  have hred : IsReduced ((Xo l).XF c) :=
    (GlobalTheory.isReduced_isNormalScheme_isLocallyNoetherian_of_smooth_over_field _ _ (pullback.snd _ _) inferInstance).1
  obtain ⟨ν₂, hν₂⟩ := sabComp pullCubComp E H _ _ _ _ _ _ _ _ ν₁ Y.m0.toSABMap
  have hover : r ≫ (Xo l₀).s = (pullback.fst _ _ ≫ r₁) ≫ (Xo l₀).s := by
    have := mono_spMap_of_isDedFrac hD₀
    rw [← cancel_mono (spMap B.β), Category.assoc, ← Cpt_j_over B.C, ← Category.assoc, ← a.j_comm, Category.assoc,
      a.π_over, ← Category.assoc, Cpt_j_over, Category.assoc, ← spMap_comp, hbβ, spMap_comp, spMap_comp,
      Category.assoc, Category.assoc, reassoc_of% hr₁, pullback.condition_assoc]
  obtain ⟨e₁, e₂⟩ := GlobalTheory.LevUniq.map_to_univ_unique h1 h2 h3 E H D l₀ l (Xo l₀) _ _ _ _ Y.oF r _ ν ν₂ hred hover hlev
    (levComp_comp Y.m0 hlev₁ ν₂ hν₂)
  obtain ⟨h, mu', hh, -, -, hj, hφ, hf⟩ := GlobalTheory.Models.Cpt.Above.exists_lift E H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    B.C C' (ofModel Y) (RingHom.id _) b (IntermediateField.inclusion c.le).toRingHom r₁ ν₁ a' (pullback.fst _ _)
    Y.m0.toSABMap a.π a.mu a.π_over hβ hbβ pullback.condition
    (by rw [a.j_comm, e₁, Category.assoc]) (by rw [a.φ_comm, e₂, hν₂, Category.assoc])
  exact GlobalTheory.descends_of_above E H D l (Xo l) c O β Y _ (k.comp B.β) C' b ⟨h, hh, hf a.fin, mu', hj, hφ⟩ hD₁ hβ hbβ
end GlobalTheory.RaisedDescends
end
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.raised_model_level_one_descends : Out.Laws → Out.Laws2 → Out.Laws3 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (Xo : ∀ l : Level H, Moduli D l) (n N : ℕ) (T : Top Xo n N), ToroidalLevelCompatibility (H := H) (D := D) → ∀ (l₀ : Level H) (B : BaseModel T l₀) (l : Level H) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model (Xo l) c β), 0 < n → l₀.Dvd l → l.A = 1 → IsDedFrac β → Raises B Y → Y.Descends := by
  first | exact @GlobalTheory.RaisedDescends.descends_of_raises | exact GlobalTheory.RaisedDescends.descends_of_raises | (intros; apply GlobalTheory.RaisedDescends.descends_of_raises <;> assumption)
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
namespace GlobalTheory.Models
theorem System.levelStructureConditions_and_splitFibres : (∀ (T K : Type) [CommRing T] [IsDomain T] [IsDiscreteValuationRing T] [Field K] [Algebra T K] [IsFractionRing T K] (G G' : Over (Sp T)) [GrpObj G] [GrpObj G'], IsSemiAbelian G → IsSemiAbelian G' → ∀ f : (Over.pullback (spMap (algebraMap T K))).obj G ⟶ (Over.pullback (spMap (algebraMap T K))).obj G', IsMonHom f → ∃! F : G ⟶ G', IsMonHom F ∧ (Over.pullback (spMap (algebraMap T K))).map F = f) → Out.Laws → Out.Laws2 → Out.Laws3 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (Xo : ∀ l : Level H, Moduli D l), 1 ≤ D.p + D.q → ToroidalLevelCompatibility (H := H) (D := D) → ∀ (S : System Xo) p W hp hW (i : Idx H p), (S.Y p W hp hW i).LevelStructureConditions p ∧ (S.Y p W hp hW i).SplitFibres := by
  intro hext L1 L2 L3 E _ _ _ H D Xo hpq hlev S p W hp hW i
  obtain ⟨l₀, h, hR⟩ := S.raises p W hp hW i
  have hdvd : l₀.Dvd i.l := ((GlobalTheory.T.primeToPart_level_exists_unique_mono E H p hp).2.1 i.l l₀ h).1
  obtain ⟨hded, hunit, -⟩ := (GlobalTheory.T.coefficientField_integers_dedekind_fractionField E H i.l i.c).2.2.2 p W hp hW
  have hgood : Good (S.Y p W hp hW i).t := by
    obtain ⟨b, r, ν, -, -, ⟨A⟩⟩ := hR
    exact good_pullback L3.gtBaseChange E H _ _ _ _ A.π A.mu (S.B (S.ch p) l₀ h.1).good
  refine ⟨⟨?_, fun hA => ?_, ?_, ?_, ?_, ?_⟩, hgood.2.1⟩
  · exact GlobalTheory.T.levelAut_acts_on_raised_model L1 L2 L3 E H D Xo _ _ _ hpq l₀ _ i.l i.c _ _ _ hdvd hded hR
  · exact GlobalTheory.T.raised_model_level_one_descends L1 L2 L3 E H D Xo _ _ _ hlev l₀ _ i.l i.c _ _ _ (S.aux _).1.pos hdvd hA hded hR
  · exact GlobalTheory.T.pushforward_polarisationBundle_invertible_on_model L1 L2 L3 E H D i.l _ _ _ _ _ _ (S.Y p W hp hW i).oF _ _ (ofModel (S.Y p W hp hW i)) hded
      hgood.2.2
  · obtain ⟨U, hU, hσ⟩ := GlobalTheory.torsion_section_extends_abLocus E H D i.l _ i.c _ _ (S.Y p W hp hW i) hded hgood.1
    exact ⟨U, hU, fun a n hn => ⟨hσ _ n (hunit n hn), hσ _ n (hunit n hn)⟩⟩
  · intro V K _ _ _ _ _ _ _
    exact GlobalTheory.goodRedExt_of_isDiscreteValuationRing hext E H D i.l _ i.c _ _ _ V K
  · intro V C _ _ _ _ _ _ _ hV _
    exact GlobalTheory.GoodRedUnitBall.goodRedExt_unitBall hext E H D Xo _ _ _ l₀ _ i.l i.c _ _ _ hR V C hV
end GlobalTheory.Models
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.localModel_oneModel_and_splitFibres : (∀ (T K : Type) [CommRing T] [IsDomain T] [IsDiscreteValuationRing T] [Field K] [Algebra T K] [IsFractionRing T K] (G G' : Over (Sp T)) [GrpObj G] [GrpObj G'], IsSemiAbelian G → IsSemiAbelian G' → ∀ f : (Over.pullback (spMap (algebraMap T K))).obj G ⟶ (Over.pullback (spMap (algebraMap T K))).obj G', IsMonHom f → ∃! F : G ⟶ G', IsMonHom F ∧ (Over.pullback (spMap (algebraMap T K))).map F = f) → Out.Laws → Out.Laws2 → Out.Laws3 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (Xo : ∀ l : Level H, Moduli D l), 1 ≤ D.p + D.q → ToroidalLevelCompatibility (H := H) (D := D) → ∀ (S : System Xo) p W hp hW (i : Idx H p), (S.Y p W hp hW i).LevelStructureConditions p ∧ (S.Y p W hp hW i).SplitFibres := by
  first | exact @GlobalTheory.Models.System.levelStructureConditions_and_splitFibres | exact GlobalTheory.Models.System.levelStructureConditions_and_splitFibres | (intros; apply GlobalTheory.Models.System.levelStructureConditions_and_splitFibres <;> assumption)
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
namespace GlobalTheory.Models
theorem system_clauses : (∀ (T K : Type) [CommRing T] [IsDomain T] [IsDiscreteValuationRing T] [Field K] [Algebra T K] [IsFractionRing T K] (G G' : Over (Sp T)) [GrpObj G] [GrpObj G'], IsSemiAbelian G → IsSemiAbelian G' → ∀ f : (Over.pullback (spMap (algebraMap T K))).obj G ⟶ (Over.pullback (spMap (algebraMap T K))).obj G', IsMonHom f → ∃! F : G ⟶ G', IsMonHom F ∧ (Over.pullback (spMap (algebraMap T K))).map F = f) → Out.Laws → Out.Laws2 → Out.Laws3 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (Xo : ∀ l : Level H, Moduli D l), 1 ≤ D.p + D.q → ToroidalLevelCompatibility (H := H) (D := D) → ∀ (S : System Xo) p W hp hW, N2 (S.Y p W hp hW) := by
  intro hext L1 L2 L3 E _ _ _ H D Xo hD hN S p W hp hW
  refine ⟨fun i => (GlobalTheory.T.localModel_oneModel_and_splitFibres hext L1 L2 L3 E H D Xo hD hN S p W hp hW i).1, ?_⟩
  obtain ⟨hnp, hodd, h3, h4⟩ := S.aux (S.ch p)
  have hcop := (GlobalTheory.T.exists_two_inert_odd_primes_coprime_level E H).2 _ (S.aux (S.ch p))
  obtain ⟨-, hl2, hl3⟩ := GlobalTheory.T.primeToPart_level_exists_unique_mono E H p hp
  have key : ∀ i i₂ : Idx H p, i.l.Dvd i₂.l → i.c.F ≤ i₂.c.F →
      ∃ π : (S.Y p W hp hW i₂).X ⟶ (S.Y p W hp hW i).X, ∀ b : i.c.V W →+* i₂.c.V W, IsIncl b →
        IsTransition (S.Y p W hp hW i) (S.Y p W hp hW i₂) b π := by
    intro i i₂ hl hc
    obtain ⟨b, hb⟩ := exists_isIncl (W := W) hc
    obtain ⟨l₀, h₀, hr⟩ := S.raises p W hp hW i
    obtain ⟨l₀', h₀', hr'⟩ := S.raises p W hp hW i₂
    obtain ⟨π, hπ⟩ := GlobalTheory.T.exists_transition_map_raised_models hext L1 L2 L3 E H D Xo _ _ (S.T (S.ch p)) hN l₀ l₀' _ _ i.l i.c _ _
      (S.Y p W hp hW i) i₂.l i₂.c _ _ (S.Y p W hp hW i₂) b hnp.pos ⟨_, dvd_rfl⟩ (hl3 _ _ _ _ h₀ h₀' hl)
      (hl2 _ _ h₀).1 (hl2 _ _ h₀').1 hl hc ((GlobalTheory.T.coefficientField_integers_dedekind_fractionField E H i.l i.c).2.2.2 p W hp hW).1
      ((GlobalTheory.T.coefficientField_integers_dedekind_fractionField E H i₂.l i₂.c).2.2.2 p W hp hW).1 hb hr hr'
    exact ⟨π, fun b' hb' => isIncl_unique hb hb' ▸ hπ⟩
  choose π hπ using key
  obtain ⟨Ag, hAg⟩ := GlobalTheory.T.cm_models_siegel_family_comparison L1 L2 L3 E H D Xo _ _ (S.T (S.ch p)) hN p hp (S.ch_ne p).symm hnp ⟨_, rfl⟩
  refine ⟨π, hπ, S.n (S.ch p), S.J (S.ch p), Ag, hnp, hodd, S.ch_ne p, ?_, hcop, ?_⟩
  · have h2 : 3 ≤ S.n (S.ch p) := by
      have := hnp.two_le
      obtain ⟨k, hk⟩ := hodd
      omega
    exact h2.trans (Nat.le_self_pow (by have := S.J_pos (S.ch p); omega) _)
  · intro i i₁ hl hc b z hb hz hM hMb hA hF
    obtain ⟨l₀, h₀, hr⟩ := S.raises p W hp hW i
    obtain ⟨l₀', h₀', hr'⟩ := S.raises p W hp hW i₁
    have h₁ : IsPrimeToPart l₀' i.l p := by
      obtain ⟨a1, a2, a3⟩ := h₀'
      exact ⟨a1, hM ▸ a2, hMb ▸ a3⟩
    obtain rfl : l₀' = l₀ := (hl2 _ _ h₀).2.2 _ h₁
    exact hAg W l₀' _ i.l i₁.l i.c i₁.c _ _ b z _ hW h₀ (hcop _) hb hz hM hMb hA hF hr hr' (hπ i i₁ hl hc b hb)
end GlobalTheory.Models
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
set_option maxHeartbeats 1000000
theorem solution : (∀ (T K : Type) [CommRing T] [IsDomain T] [IsDiscreteValuationRing T] [Field K] [Algebra T K] [IsFractionRing T K] (G G' : Over (Sp T)) [GrpObj G] [GrpObj G'], IsSemiAbelian G → IsSemiAbelian G' → ∀ f : (Over.pullback (spMap (algebraMap T K))).obj G ⟶ (Over.pullback (spMap (algebraMap T K))).obj G', IsMonHom f → ∃! F : G ⟶ G', IsMonHom F ∧ (Over.pullback (spMap (algebraMap T K))).map F = f) → Out.Laws → Out.Laws2 → Out.Laws3 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (Xo : ∀ l : Level H, Moduli D l), 1 ≤ D.p + D.q → ToroidalLevelCompatibility (H := H) (D := D) → ∀ (S : System Xo) p W hp hW, N2 (S.Y p W hp hW) := by
  first | exact @GlobalTheory.Models.system_clauses | exact GlobalTheory.Models.system_clauses | (intros; apply GlobalTheory.Models.system_clauses <;> assumption)
