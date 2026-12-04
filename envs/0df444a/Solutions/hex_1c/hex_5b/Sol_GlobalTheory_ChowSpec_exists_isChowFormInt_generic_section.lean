-- Prove2me | solution 1 for GlobalTheory.ChowSpec.exists_isChowFormInt_generic_section
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:43:18.257919+00:00
-- url     : https://prove2.me/submissions/e68e6519-edb6-48ce-933a-34d90778ad49

import Mathlib
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Definitions.hex_a3.hex_30.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsAlgebraicIndependentGenericPoint
import Definitions.hex_ed.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProjPointIdealMemProjComponentsOfIsProjPureDim
import Definitions.hex_b8.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFormDegreeLeHilbertDegreeEvalNeZero
import Definitions.hex_89.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChowFormGenericHyperplaneSection
import Theorems.hex_3e.hex_35.Thm_GlobalTheory_BorelAlg_Equivariant_isHomogeneous
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_75.hex_db.Thm_GlobalTheory_ChowHt_IsChowFormCycle_homog
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_c4.hex_3d.Thm_GlobalTheory_ChowHt_IsChowFormCycle_zero_iff_of_isAlgClosed
import Theorems.hex_7a.hex_b8.Thm_GlobalTheory_ChowHt_IsChowFormInt_zero_iff_of_isAlgClosed
import Theorems.hex_52.hex_2c.Thm_GlobalTheory_Chow_IsBlockHomogeneous_isHomogeneous
import Theorems.hex_70.hex_f0.Thm_GlobalTheory_Chow_IsBlockHomogeneous_mul
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_a4.hex_df.Thm_GlobalTheory_IsGradedMap_sum
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f6.hex_5b.Thm_GlobalTheory_QCoh_biprodSectionsEquiv_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_b4.hex_ab.Thm_GlobalTheory_QCoh_mem_support_iff
import Theorems.hex_17.hex_6c.Thm_GlobalTheory_QCoh_pointOfPrime_primeIdealOf
import Theorems.hex_b0.hex_a7.Thm_GlobalTheory_QCoh_primeIdealOf_pointOfPrime
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_88.hex_86.Thm_GlobalTheory_QCoh_sectionsBaseLinear_apply
import Theorems.hex_1f.hex_5a.Thm_GlobalTheory_QCoh_stalkLinearEquiv_apply
import Theorems.hex_ee.hex_20.Thm_GlobalTheory_QCoh_stalkLinear_add
import Theorems.hex_7a.hex_61.Thm_GlobalTheory_QCoh_stalkLinear_zero
import Theorems.hex_4e.hex_fa.Thm_GlobalTheory_QCoh_structureRingHom_id
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_f3.hex_c1.Thm_GlobalTheory_SheafLES_map_zero_hom
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_SheafLES_res_id
import Theorems.hex_19.hex_92.Thm_GlobalTheory_SheafLES_toAbSheaf_map_hom
import Theorems.hex_83.hex_e0.Thm_GlobalTheory_SheafLES_toAbSheaf_obj_obj
import Theorems.hex_b0.hex_1d.Thm_GlobalTheory_SheafPull_closedEquiv_apply
import Theorems.hex_fc.hex_64.Thm_GlobalTheory_SheafPull_pushEquiv_apply
import Theorems.hex_38.hex_d8.Thm_GlobalTheory_Twist_zfun_zpowSec
import Theorems.hex_99.hex_c5.Thm_GlobalTheory_Twist_zfun_zpull
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_27.hex_b5.Thm_GlobalTheory_cechAbAug_apply
import Theorems.hex_46.hex_e3.Thm_GlobalTheory_cechAbCubeMap_app_apply
import Theorems.hex_82.hex_57.Thm_GlobalTheory_cechAbHMap_id
import Theorems.hex_73.hex_ea.Thm_GlobalTheory_cechAbHZeroEquiv_symm_apply
import Theorems.hex_72.hex_b0.Thm_GlobalTheory_coh_disjointEquiv_apply
import Theorems.hex_45.hex_09.Thm_GlobalTheory_coh_sigmaEquiv_lof
import Theorems.hex_c9.hex_f6.Thm_GlobalTheory_interNumOn_id
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_a8.hex_a9.Thm_GlobalTheory_presheafCechHZeroEquiv_symm_apply
import Theorems.hex_1a.hex_17.Thm_GlobalTheory_quotientMapCSupSpanLinFormEquiv_mk
import Theorems.hex_58.hex_27.Thm_GlobalTheory_quotientSpanLinFormEquiv_mk
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
import Theorems.hex_78.hex_d6.Thm_GlobalTheory_topSelf_zero
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Cube.SemiHom.homology_cechClass
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.Kempf.interSheaf_map_hom_app
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_map
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_obj
attribute [local simp] GlobalTheory.Kempf.toInter_app_hom_app
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.ProjSpace.ptEquiv_mk
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.biprodSectionsEquiv_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.pointOfPrime_primeIdealOf
attribute [local simp] GlobalTheory.QCoh.primeIdealOf_pointOfPrime
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.QCoh.sectionsBaseLinear_apply
attribute [local simp] GlobalTheory.QCoh.stalkLinearEquiv_apply
attribute [local simp] GlobalTheory.QCoh.stalkLinear_add
attribute [local simp] GlobalTheory.QCoh.stalkLinear_zero
attribute [local simp] GlobalTheory.QCoh.structureRingHom_id
attribute [local simp] GlobalTheory.SheafLES.map_id
attribute [local simp] GlobalTheory.SheafLES.map_zero_hom
attribute [local simp] GlobalTheory.SheafLES.res_id
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_map_hom
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_obj_obj
attribute [local simp] GlobalTheory.SheafPull.closedEquiv_apply
attribute [local simp] GlobalTheory.SheafPull.pushEquiv_apply
attribute [local simp] GlobalTheory.Twist.zfun_zpowSec
attribute [local simp] GlobalTheory.Twist.zfun_zpull
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.cechAbAug_apply
attribute [local simp] GlobalTheory.cechAbCubeMap_app_apply
attribute [local simp] GlobalTheory.cechAbHMap_id
attribute [local simp] GlobalTheory.cechAbHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.coh.disjointEquiv_apply
attribute [local simp] GlobalTheory.coh.sigmaEquiv_lof
attribute [local simp] GlobalTheory.interNumOn_id
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.presheafCechHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.quotientMapCSupSpanLinFormEquiv_mk
attribute [local simp] GlobalTheory.quotientSpanLinFormEquiv_mk
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply
attribute [local simp] GlobalTheory.topSelf_zero
attribute [local simp] P2M_GlobalTheory_SheafLES___map_026ec4bafb10
attribute [local simp] P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
attribute [local simp] P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
attribute [local simp] P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60


section
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.ChowHt GlobalTheory.CompHt Filter
open scoped ENNReal
namespace GlobalTheory.ChowSpec
attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.algebraMvPolynomial
set_option autoImplicit false in
open MvPolynomial Filter in
open scoped ENNReal in
attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.algebraMvPolynomial in
private theorem isWeightedHomogeneous_aeval_of_forall {R S σ τ Γ Δ : Type} [CommSemiring R]
    [CommSemiring S] [Algebra R S] [AddCommMonoid Γ] [AddCommMonoid Δ] {w : σ → Γ}
    {w' : τ → Δ} (g : Γ →+ Δ) {p : MvPolynomial σ R} {m : Γ}
    (hp : IsWeightedHomogeneous w p m) (φ : σ → MvPolynomial τ S)
    (hφ : ∀ v, IsWeightedHomogeneous w' (φ v) (g (w v))) :
    IsWeightedHomogeneous w' (aeval φ p) (g m) := by
  rw [p.as_sum, map_sum, ← mem_weightedHomogeneousSubmodule]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [mem_weightedHomogeneousSubmodule, aeval_monomial, Finsupp.prod]
  have hw : Finsupp.weight w s = m := hp (mem_support_iff.mp hs)
  have hm : g m = 0 + ∑ v ∈ s.support, s v • g (w v) := by
    rw [zero_add, ← hw, Finsupp.weight_apply, Finsupp.sum, map_sum]
    simp [map_nsmul]
  rw [hm, MvPolynomial.algebraMap_apply]
  exact (isWeightedHomogeneous_C w' _).mul
    (IsWeightedHomogeneous.prod _ _ _ fun v _ => (hφ v).pow _)
end GlobalTheory.ChowSpec
end
end

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.ChowHt GlobalTheory.CompHt Filter
open scoped ENNReal
open GlobalTheory GlobalTheory.ChowSpec
attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.algebraMvPolynomial
set_option autoImplicit false
open MvPolynomial Filter
open scoped ENNReal
attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.algebraMvPolynomial
namespace GlobalTheory.ChowSpec
namespace _root_.GlobalTheory.ChowSpec
theorem _root_.solution : ∀ (K L : Type) [Field K] [Field L] (N : ℕ) [Algebra K L] [Algebra (MvPolynomial (Fin N) K) L] [IsScalarTower K (MvPolynomial (Fin N) K) L] [IsFractionRing (MvPolynomial (Fin N) K) L] (P : Ideal (MvPolynomial (Fin N) K)) (D δ : ℕ) (f : MvPolynomial (Fin (D + 1 + 1) × Fin N) K), (∀ g ∈ P, ∀ n : ℕ, homogeneousComponent n g ∈ P) → _root_.GlobalTheory.ChowHt.IsChowFormInt P (D + 1) δ f → ∃ f' : MvPolynomial (Fin (D + 1) × Fin N) L, _root_.GlobalTheory.ChowHt.IsChowFormInt (P.map (MvPolynomial.map (algebraMap K L) : MvPolynomial (Fin N) K →+* MvPolynomial (Fin N) L) ⊔ Ideal.span {(∑ j : Fin N, C (algebraMap (MvPolynomial (Fin N) K) L (X j)) * X j : MvPolynomial (Fin N) L)}) D δ f' := by
  intro K L _ _ N _ _ _ _ P D δ f hP hf
  set t : Fin N → L := fun j => algebraMap (MvPolynomial (Fin N) K) L (X j) with ht
  set φ := _root_.GlobalTheory.ChowSpec.lastSubst (D + 1) t with hφ
  set f' : MvPolynomial (Fin (D + 1) × Fin N) L := aeval (R := K) φ f with hf'
  have hfhom : _root_.GlobalTheory.Chow.IsBlockHomogeneous f (fun _ => δ) :=
    _root_.GlobalTheory.ChowHt.isMultiHomogeneous_iff_block.1 hf.homog
  have hf'hom : _root_.GlobalTheory.Chow.IsBlockHomogeneous f' (fun _ => δ) := by
    unfold _root_.GlobalTheory.Chow.IsBlockHomogeneous at hfhom ⊢
    let g : (Fin (D + 1 + 1) → ℕ) →+ (Fin (D + 1) → ℕ) :=
      { toFun := fun a i => a i.castSucc, map_zero' := rfl, map_add' := fun _ _ => rfl }
    refine isWeightedHomogeneous_aeval_of_forall (S := L) g hfhom φ ?_
    rintro ⟨i, j⟩
    induction i using Fin.lastCases with
    | last =>
      have hg : g (_root_.GlobalTheory.Chow.blockWeight (Fin.last (D + 1), j)) = 0 := by
        funext i
        simp [g, _root_.GlobalTheory.Chow.blockWeight, Pi.single_apply, Fin.castSucc_ne_last]
      rw [hφ, _root_.GlobalTheory.ChowSpec.lastSubst_last, hg]
      exact isWeightedHomogeneous_C _ _
    | cast i =>
      have hg : g (_root_.GlobalTheory.Chow.blockWeight (i.castSucc, j)) = _root_.GlobalTheory.Chow.blockWeight (i, j) := by
        funext i'
        simp [g, _root_.GlobalTheory.Chow.blockWeight, Pi.single_apply]
      rw [hφ, _root_.GlobalTheory.ChowSpec.lastSubst_castSucc, hg]
      exact isWeightedHomogeneous_X _ _ _
  refine ⟨f', _root_.GlobalTheory.ChowHt.isMultiHomogeneous_iff_block.2 hf'hom, ?_, ?_⟩
  · have hkey : MvPolynomial.map (algebraMap (MvPolynomial (Fin N) K) L)
        (_root_.GlobalTheory.ChowSpec.lastEquiv K N (D + 1) f) = f' := by
      rw [hf']
      change ((MvPolynomial.map (algebraMap (MvPolynomial (Fin N) K) L)).comp
        (_root_.GlobalTheory.ChowSpec.lastEquiv K N (D + 1)).toRingHom) f = (aeval φ).toRingHom f
      congr 1
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun v => ?_)
      · simp [_root_.GlobalTheory.ChowSpec.lastEquiv, MvPolynomial.algebraMap_apply,
          IsScalarTower.algebraMap_apply K (MvPolynomial (Fin N) K) L]
      · rcases v with ⟨i, j⟩
        induction i using Fin.lastCases <;> simp [_root_.GlobalTheory.ChowSpec.lastEquiv, hφ, ht]
    set F := _root_.GlobalTheory.ChowSpec.lastEquiv K N (D + 1) f with hF
    have hFirr : Irreducible F :=
      (MulEquiv.irreducible_iff (_root_.GlobalTheory.ChowSpec.lastEquiv K N (D + 1))).2
        hf.irred
    have hF0 : F ≠ 0 := hFirr.ne_zero
    have hFprime : Prime F := UniqueFactorizationMonoid.irreducible_iff_prime.1 hFirr
    have hδ : 0 < δ := by
      rcases Nat.eq_zero_or_pos δ with h | h
      · exfalso
        subst h
        have hh := hfhom.isHomogeneous
        simp only [Finset.sum_const_zero] at hh
        have hf0 := hf.ne_zero
        have hC : f = C (coeff 0 f) :=
          (totalDegree_eq_zero_iff_eq_C).1 (by simpa using hh.totalDegree hf0)
        have hc : coeff 0 f ≠ 0 := fun h0 => hf0 (by rw [hC, h0, C_0])
        apply hf.irred.not_isUnit
        rw [hC]
        exact hc.isUnit.map C
      · exact h
    have hf'0 : f' ≠ 0 := by
      rw [← hkey]
      exact fun h => hF0 ((map_eq_zero_iff _
        (MvPolynomial.map_injective _ (IsFractionRing.injective (MvPolynomial (Fin N) K) L))).1 h)
    have hnotunit : ¬ IsUnit f' := by
      intro hu
      obtain ⟨r, hr, hfr⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).1 hu
      have hh := hf'hom.isHomogeneous
      rw [hfr] at hh
      have h0 := hh (show coeff 0 (C r) ≠ 0 by simpa using hr.ne_zero)
      simp at h0
      omega
    have hdisj : Disjoint ((Submonoid.map (C : MvPolynomial (Fin N) K →+*
        MvPolynomial (Fin (D + 1) × Fin N) (MvPolynomial (Fin N) K))
          (nonZeroDivisors (MvPolynomial (Fin N) K))) :
            Set (MvPolynomial (Fin (D + 1) × Fin N) (MvPolynomial (Fin N) K)))
        (↑(Ideal.span {F}) : Set (MvPolynomial (Fin (D + 1) × Fin N) (MvPolynomial (Fin N) K))) := by
      rw [Set.disjoint_left]
      rintro _ ⟨s, hs, rfl⟩ hmem
      obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.1 hmem
      apply hnotunit
      have hs0 : algebraMap (MvPolynomial (Fin N) K) L s ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hs
      have hmapped := congrArg (MvPolynomial.map (algebraMap (MvPolynomial (Fin N) K) L)) hg
      rw [map_mul, hkey, map_C] at hmapped
      exact isUnit_of_mul_isUnit_right (hmapped ▸ hs0.isUnit.map C)
    have hprime := IsLocalization.isPrime_of_isPrime_disjoint
      (Submonoid.map (C : MvPolynomial (Fin N) K →+*
        MvPolynomial (Fin (D + 1) × Fin N) (MvPolynomial (Fin N) K))
          (nonZeroDivisors (MvPolynomial (Fin N) K)))
      (MvPolynomial (Fin (D + 1) × Fin N) L) (Ideal.span {F})
      ((Ideal.span_singleton_prime hF0).2 hFprime) hdisj
    rw [Ideal.map_span, Set.image_singleton] at hprime
    have hF' : algebraMap (MvPolynomial (Fin (D + 1) × Fin N) (MvPolynomial (Fin N) K))
        (MvPolynomial (Fin (D + 1) × Fin N) L) F = f' := hkey
    rw [hF'] at hprime
    exact ((Ideal.span_singleton_prime hf'0).1 hprime).irreducible
  · intro u
    set ũ : Fin (D + 1 + 1) × Fin N → AlgebraicClosure L := fun v =>
      Fin.lastCases (motive := fun _ => AlgebraicClosure L) (algebraMap L (AlgebraicClosure L) (t v.2))
        (fun i => u (i, v.2)) v.1 with hũ
    have hev : aeval u f' = aeval ũ f := by
      rw [hf']
      change ((aeval u).restrictScalars K) (aeval φ f) = aeval ũ f
      rw [← AlgHom.comp_apply, comp_aeval]
      refine congrArg (fun x => (aeval x) f) (funext fun v => ?_)
      rcases v with ⟨i, j⟩
      induction i using Fin.lastCases <;> simp [hφ, hũ]
    have hPhom : Ideal.IsHomogeneous (homogeneousSubmodule (Fin N) K) P := by
      intro i r hr
      convert hP r hr i using 1
      conv_lhs => rw [← sum_homogeneousComponent r]
      rw [DirectSum.decompose_sum, DFinsupp.finset_sum_apply, AddSubmonoidClass.coe_finset_sum,
        Finset.sum_eq_single i]
      · exact DirectSum.decompose_of_mem_same _ (homogeneousComponent_mem i r)
      · intro b _ hb
        exact DirectSum.decompose_of_mem_ne _ (homogeneousComponent_mem b r) hb
      · intro hi
        have h0 : homogeneousComponent i r = 0 :=
          homogeneousComponent_eq_zero i r (by simp at hi; omega)
        rw [h0, DirectSum.decompose_zero]
        rfl
    have hideal : ∀ y : Fin N → AlgebraicClosure L,
        (∀ g ∈ P.map (MvPolynomial.map (algebraMap K L) : MvPolynomial (Fin N) K →+* MvPolynomial (Fin N) L) ⊔
          Ideal.span {(∑ j : Fin N, C (t j) * X j : MvPolynomial (Fin N) L)}, aeval y g = 0) ↔
        (∀ g ∈ P, aeval y g = 0) ∧ ∑ j, ũ (Fin.last (D + 1), j) * y j = 0 := by
      intro y
      have hmap : ∀ g : MvPolynomial (Fin N) K,
          aeval y (MvPolynomial.map (algebraMap K L) g) = aeval y g := fun g => aeval_map_algebraMap L y g
      have hlin : aeval y (∑ j : Fin N, C (t j) * X j : MvPolynomial (Fin N) L) =
          ∑ j, ũ (Fin.last (D + 1), j) * y j := by
        simp [hũ]
      constructor
      · intro H
        refine ⟨fun g hg => ?_, ?_⟩
        · rw [← hmap]
          exact H _ (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hg))
        · rw [← hlin]
          exact H _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
      · rintro ⟨H1, H2⟩ g hg
        have hle : P.map (MvPolynomial.map (algebraMap K L) : MvPolynomial (Fin N) K →+* MvPolynomial (Fin N) L) ⊔
            Ideal.span {(∑ j : Fin N, C (t j) * X j : MvPolynomial (Fin N) L)} ≤
            RingHom.ker (aeval y : MvPolynomial (Fin N) L →ₐ[L] AlgebraicClosure L) := by
          refine sup_le (Ideal.map_le_iff_le_comap.2 fun g hg => ?_) ((Ideal.span_singleton_le_iff_mem _).2 ?_)
          · simpa [RingHom.mem_ker, hmap] using H1 g hg
          · simpa [RingHom.mem_ker, hlin] using H2
        exact RingHom.mem_ker.1 (hle hg)
    rw [hev, hf.zero_iff_of_isAlgClosed hPhom ũ]
    constructor
    · rintro ⟨y, hy0, hyP, hyu⟩
      rw [Fin.forall_fin_succ'] at hyu
      exact ⟨y, hy0, (hideal y).2 ⟨hyP, hyu.2⟩, fun i => by simpa [hũ] using hyu.1 i⟩
    · rintro ⟨y, hy0, hyI, hyu⟩
      obtain ⟨hyP, hyh⟩ := (hideal y).1 hyI
      exact ⟨y, hy0, hyP, Fin.forall_fin_succ'.2 ⟨fun i => by simpa [hũ] using hyu i, hyh⟩⟩
end _root_.GlobalTheory.ChowSpec
end GlobalTheory.ChowSpec
