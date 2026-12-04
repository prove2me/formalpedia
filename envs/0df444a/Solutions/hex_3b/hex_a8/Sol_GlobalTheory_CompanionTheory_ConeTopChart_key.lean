-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeTopChart.key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:02:12.087481+00:00
-- url     : https://prove2.me/submissions/5be4d36f-7a20-457d-8a01-81ce85c19cea

import Mathlib
import Definitions.hex_d9.hex_cb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_ZeroC
import Definitions.hex_01.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreSt
import Definitions.hex_86.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RepUnique
import Definitions.hex_bd.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLocalFrameOfCoords
import Definitions.hex_4e.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalGradedClassRepresentative
import Definitions.hex_e4.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupListRepresentativeOfForms
import Definitions.hex_2a.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniqueTopGradedRep
import Theorems.hex_67.hex_fb.Thm_GlobalTheory_CompanionTheory_ConeTopChart_term_id
import Theorems.hex_9e.hex_6b.Thm_GlobalTheory_CompanionTheory_ConeTopChart_back_zero
import Theorems.hex_75.hex_29.Thm_GlobalTheory_CompanionTheory_ConeTopChart_lift_sub
import Theorems.hex_9b.hex_93.Thm_GlobalTheory_CompanionTheory_ConeTopChart_lift_sub_mem_ideal
import Theorems.hex_a2.hex_64.Thm_GlobalTheory_CompanionTheory_ConeTopChart_addC_near
import Theorems.hex_df.hex_f2.Thm_CrystallineSemistableComparison_Auxff_term_id
import Theorems.hex_63.hex_f6.Thm_CrystallineSemistableComparison_Pb_Cut_frame_shift_domain
import Theorems.hex_59.hex_ef.Thm_CrystallineSemistableComparison_Pb_ks_in
import Theorems.hex_af.hex_1d.Thm_GlobalTheory_CompanionTheory_CupAssocC_term_id
import Theorems.hex_9e.hex_0c.Thm_GlobalTheory_CompanionTheory_CupRep_cech_d_h0_eval
import Theorems.hex_a4.hex_5f.Thm_GlobalTheory_CompanionTheory_CupRep_d_mem
import Theorems.hex_ae.hex_2e.Thm_GlobalTheory_CompanionTheory_CupRep_d_mul
import Theorems.hex_b0.hex_b2.Thm_GlobalTheory_CompanionTheory_CupRep_fc_mem
import Theorems.hex_7b.hex_42.Thm_GlobalTheory_CompanionTheory_CupRep_form_mul
import Theorems.hex_3c.hex_42.Thm_GlobalTheory_CompanionTheory_CupRep_mem_FC
import Theorems.hex_dd.hex_e5.Thm_GlobalTheory_CompanionTheory_CupRep_near
import Theorems.hex_04.hex_db.Thm_GlobalTheory_CompanionTheory_DPFil_isFil_sFil
import Theorems.hex_35.hex_3f.Thm_GlobalTheory_CompanionTheory_GrpMain_Res_congr
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_20.hex_1f.Thm_P2M_FubiniStudyChowHeightFormula__Adr_IsExp_mul_40f3e60cbb53
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CrystallineSemistableComparison.Pb.Cut.frame_shift_domain
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb GlobalTheory.CompanionTheory.ConeLocal
open GlobalTheory.CatH (face toLast)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeTopChart
open GlobalTheory.CompanionTheory.CupRep GlobalTheory.CompanionTheory.CocProd
variable {K : Type} [Field K] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of K)}
namespace GlobalTheory.CompanionTheory.ConeTopChart
theorem _root_.solution {s : ℕ} {V : X.Opens} {n : ℕ} {t : Fin (n + 1) → Γ(X, V)} {E : Frame (sP (KS q s {V})) (n + 1)}
    {ε : Γ(X, V) ≃+* (sP (KS q s {V})).A.obj E.D} (hL : IsLoc q s t E ε) (σ : ∀ T, E.D ⟶ T) (x : Γ(X, V)) :
    ∃ G : CH.Cn (CH.modF (sP (KS q s {V})).A) n,
      (∀ u : ComposableArrows (KS q s {V}).FullSubcategory n,
        (show (sP (KS q s {V})).A.obj (u.obj (Fin.last n)) from G u) ∈ (sFil (KS q s {V}) ((n : ℤ) + 1)).S _) ∧
      ∀ u : ComposableArrows (KS q s {V}).FullSubcategory (n + 1),
        (show (sP (KS q s {V})).A.obj (u.obj (Fin.last (n + 1))) from xdtC (q := q) s V t x u) -
          (E.form σ id (ε x) u + (show (sP (KS q s {V})).A.obj (u.obj (Fin.last (n + 1))) from CH.d _ n G u)) ∈
          (sFil (KS q s {V}) ((n : ℤ) + 1 + 1)).S _ := by
  have hF := GlobalTheory.CompanionTheory.DPFil.isFil_sFil (KS q s {V})
  have hc : E.GrConst (sFil (KS q s {V})) := hL.1
  let ℓ : Fin (n + 1) → CH.Cn (CH.modF (sP (KS q s {V})).A) 1 := fun k =>
    addC (KS q s {V}) (fun T => liftV T.obj (ks_in q s V _ T.property) (t k))
  let cc : Fin (n + 1) → Fin (n + 1) → (sP (KS q s {V})).A.obj E.D := fun k i => if k = i then 1 else 0
  let hk : Fin (n + 1) → ∀ T : (KS q s {V}).FullSubcategory, (sP (KS q s {V})).A.obj T := fun k T =>
    (show (sP (KS q s {V})).A.obj T from liftV T.obj (ks_in q s V _ T.property) (t k)) -
      ((sP (KS q s {V})).A.map (σ T)).hom (ε (t k))
  have hh : ∀ k, h0 (hk k) ∈ FC (sFil (KS q s {V}) ((1 : ℕ) : ℤ)) 0 := fun k => mem_FC.2 fun u => by
    rw [Nat.cast_one, hF.one]
    exact lift_sub_mem_ideal hL _ (σ _) (t k)
  have he : ∀ k, ℓ k - (∑ i, fc E σ ![i] (cc k i) + CH.d (CH.modF (sP (KS q s {V})).A) 0 (h0 (hk k))) ∈
      FC (sFil (KS q s {V}) ((1 + 1 : ℕ) : ℤ)) 1 := fun k => mem_FC.2 fun u => by
    have e : vl (ℓ k - (∑ i, fc E σ ![i] (cc k i) + CH.d (CH.modF (sP (KS q s {V})).A) 0 (h0 (hk k)))) u = 0 := by
      have e1 : vl (ℓ k - (∑ i, fc E σ ![i] (cc k i) + CH.d (CH.modF (sP (KS q s {V})).A) 0 (h0 (hk k)))) u =
          vl (ℓ k) u - (∑ i, E.form σ ![i] (cc k i) u + vl (CH.d (CH.modF (sP (KS q s {V})).A) 0 (h0 (hk k))) u) := by
        change vl (ℓ k) u - (vl (∑ i, fc E σ ![i] (cc k i)) u + _) = _
        congr 2
        rw [vl, Finset.sum_apply]
        rfl
      rw [e1, cech_d_h0_eval]
      exact addC_near hL σ k u
    rw [e]
    exact zero_mem _
  obtain ⟨g, hg, hn⟩ := near E σ hF hc (n + 1) ℓ cc (fun k => h0 (hk k)) hh he
  obtain ⟨H, hH, rfl⟩ := hg
  have hsum : ∑ I : Fin (n + 1) → Fin (n + 1), fc E σ I (∏ k, cc k (I k)) = fc E σ id 1 := by
    rw [Finset.sum_eq_single id]
    · congr 1
      simp [cc]
    · intro I _ hI
      obtain ⟨k, hk'⟩ : ∃ k, I k ≠ k := by
        by_contra h
        push_neg at h
        exact hI (funext h)
      have h0' : ∏ k, cc k (I k) = 0 := Finset.prod_eq_zero (Finset.mem_univ k) (by simp [cc, Ne.symm hk'])
      rw [h0']
      funext u'
      change E.form σ I 0 u' = 0
      unfold Frame.form
      rw [map_zero, mul_zero]
    · simp
  rw [hsum] at hn
  refine ⟨fun u => (show (sP (KS q s {V})).A.obj (u.obj (Fin.last n)) from H u) * ((sP (KS q s {V})).A.map (σ _)).hom (ε x),
    fun u => ?_, fun u => ?_⟩
  · have h1 := mem_FC.1 hH u
    have e : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
    rw [e] at h1
    exact Ideal.mul_mem_right _ _ h1
  · set Y := ((sP (KS q s {V})).A.map (σ (u.obj (Fin.last (n + 1))))).hom (ε x) with hY
    set P := vl (cupListC (sP (KS q s {V})).A ℓ) u with hP
    set Fc := vl (fc E σ id 1) u with hFc
    set D := vl (CH.d (CH.modF (sP (KS q s {V})).A) n H) u with hD
    have hv : (show (sP (KS q s {V})).A.obj (u.obj (Fin.last (n + 1))) from xdtC (q := q) s V t x u) =
        (show (sP (KS q s {V})).A.obj (u.obj (Fin.last (n + 1))) from CH.term (CH.modF (sP (KS q s {V})).A) u
          (zeroC (KS q s {V}) fun T => liftV T.obj (ks_in q s V _ T.property) x) (CH.front (Nat.zero_add (n + 1))) (CH.front_mono _)) * P := by
      change _ * (show (sP (KS q s {V})).A.obj (u.obj (Fin.last (n + 1))) from CH.term (CH.modF (sP (KS q s {V})).A) u
        (cupListC (sP (KS q s {V})).A ℓ) (CH.back (Nat.zero_add (n + 1))) (CH.back_mono _)) = _
      rw [term_id u _ _ _ (back_zero _)]
    have hFY : (show (sP (KS q s {V})).A.obj (u.obj (Fin.last (n + 1))) from CH.term (CH.modF (sP (KS q s {V})).A) u
          (zeroC (KS q s {V}) fun T => liftV T.obj (ks_in q s V _ T.property) x) (CH.front (Nat.zero_add (n + 1))) (CH.front_mono _)) - Y ∈
        (sFil (KS q s {V}) ((1 : ℕ) : ℤ)).S _ := by
      rw [Nat.cast_one]
      exact lift_sub hL (u.map (homOfLE (Fin.le_last _))) (σ _) x
    have hform : E.form σ id (ε x) u = Fc * Y := by
      have := form_mul E σ id (ε x) 1 u
      rwa [mul_one] at this
    have hR : P - Fc - D ∈ (sFil (KS q s {V}) ((n + 1 + 1 : ℕ) : ℤ)).S _ := mem_FC.1 hn u
    have hdm := d_mul E σ hF hc (ε x) hH u
    have hFcm : Fc ∈ (sFil (KS q s {V}) ((n + 1 : ℕ) : ℤ)).S _ := mem_FC.1 (fc_mem E σ hF id 1) u
    have hDm : D ∈ (sFil (KS q s {V}) ((n + 1 : ℕ) : ℤ)).S _ := mem_FC.1 (d_mem hH) u
    have hPm : P ∈ (sFil (KS q s {V}) ((n + 1 : ℕ) : ℤ)).S _ := by
      have h1 := hF.anti (r := ((n + 1 : ℕ) : ℤ)) (by push_cast; omega) _ hR
      have h2 := add_mem (add_mem h1 hDm) hFcm
      rwa [sub_add_cancel, sub_add_cancel] at h2
    have hm1 := hF.mul 1 (n + 1) _ hFY hPm
    rw [show 1 + (n + 1) = n + 1 + 1 by omega] at hm1
    have hall := add_mem (add_mem hm1 (Ideal.mul_mem_left _ Y hR)) hdm
    have e2 : ((n + 1 + 1 : ℕ) : ℤ) = (n : ℤ) + 1 + 1 := by push_cast; ring
    rw [e2] at hall
    rw [hv, hform]
    convert hall using 1
    ring
end GlobalTheory.CompanionTheory.ConeTopChart
