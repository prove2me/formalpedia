-- Prove2me | solution 2 for GlobalTheory.AbelianLocusCover.abelianLocus_finite_etale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T00:01:04.272951+00:00
-- url     : https://prove2.me/submissions/5ac2149d-1221-4a87-a4e6-c363eed00ee2

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_c4.hex_6b.Def_Development_AbelianVarietyTheory_Statements_HeckeInFamilies_GenericMemChart
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_17.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFiniteEtaleLatticeTorsionHom
import Definitions.hex_13.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelMapFiniteEtaleSurjective
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_66.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsIsoStalkMapOfFlatOfSurjectiveOnStalks
import Definitions.hex_fd.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GenericPartDenseProOpen
import Definitions.hex_a5.hex_22.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_MapToUniversalObjectUnique
import Definitions.hex_30.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelDescentCoefficientField
import Definitions.hex_60.hex_22.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EtaleAndSurjectiveOfDensePartMonoFiniteEtale
import Definitions.hex_ee.hex_09.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AbelianLocusFiniteEtale
import Theorems.hex_cd.hex_df.Thm_GlobalTheory_AbelianLocusCover_densePart_of_isPullback
import Theorems.hex_19.hex_fd.Thm_GlobalTheory_AbelianLocusCover_mono_of_points
import Theorems.hex_47.hex_ca.Thm_GlobalTheory_AbelianLocusCover_isPullback_fraction
import Theorems.hex_37.hex_e7.Thm_GlobalTheory_AbelianLocusCover_exists_torsion_cover
import Theorems.hex_36.hex_87.Thm_GlobalTheory_AbelianLocusCover_points_eq
import Theorems.hex_01.hex_0f.Thm_GlobalTheory_AbelianLocusCover_levelMap_etale
import Theorems.hex_87.hex_64.Thm_GlobalTheory_AbelianLocusCover_exists_densePart
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_d5.hex_a4.Thm_GlobalTheory_AmpleLocal_Sc_pow
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_e4.hex_9b.Thm_GlobalTheory_LevelCover_sab_cancel
import Theorems.hex_13.hex_2c.Thm_GlobalTheory_LevelCover_sab_comp
import Theorems.hex_73.hex_c4.Thm_GlobalTheory_LevelCover_sec_cancel
import Theorems.hex_69.hex_d3.Thm_GlobalTheory_ObjComp_sec_cancel
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_a6.hex_2e.Thm_GlobalTheory_etale_and_surjective_of_densePart_mono_finiteEtale
import Theorems.hex_79.hex_b7.Thm_GlobalTheory_isIso_stalkMap_of_flat_of_surjectiveOnStalks
import Theorems.hex_5a.hex_ab.Thm_GlobalTheory_isNormalScheme_of_smooth
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_92.hex_fb.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Model_j_s
import Theorems.hex_51.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_abLocusOne
import Theorems.hex_ca.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_abLocus_pullback
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp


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
open GlobalTheory GlobalTheory.AbelianLocusCover
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
namespace GlobalTheory.AbelianLocusCover
theorem _root_.solution : Out.Laws → Out.Laws2 → Out.Laws3 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (Xo : ∀ l : Level H, Moduli D l), ToroidalLevelCompatibility (H := H) (D := D) → ∀ (l : Level H) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model (Xo l) c β) (l₁ : Level H) (c₁ : Coeff l₁) (O₁ : Type) [CommRing O₁] (β₁ : O₁ →+* c₁.F) (Y₁ : Model (Xo l₁) c₁ β₁) (b : O →+* O₁) (π : Y₁.X ⟶ Y.X) (N : ℕ), IsDedFrac β → IsDedFrac β₁ → IsInc (c.F.val.toRingHom.comp β) (c₁.F.val.toRingHom.comp β₁) b → Etale (spMap b) → (∃ n e : ℕ, n.Prime ∧ IsUnit (n : O) ∧ N = n ^ e) → l₁.M = l.M → l₁.Mb = l.Mb → l₁.A = Nat.lcm l.A N → c.F ≤ c₁.F → (∀ x : c₁.F, ∃ (y : O₁) (z : O), z ≠ 0 ∧ x * β₁ (b z) = β₁ y) → AbOpen Y.t.G → IsTransition Y Y₁ b π → ∀ (U : Y.X.Opens) (U₁ : Y₁.X.Opens), (U : Set Y.X) = abLocus Y.t.G → (U₁ : Set Y₁.X) = abLocus Y₁.t.G → ∃ e : U₁.toScheme ⟶ pullback (U.ι ≫ Y.s) (spMap b), e ≫ pullback.fst _ _ ≫ U.ι = U₁.ι ≫ π ∧ e ≫ pullback.snd _ _ = U₁.ι ≫ Y₁.s ∧ IsFinite e ∧ Etale e ∧ Surjective e := by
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
