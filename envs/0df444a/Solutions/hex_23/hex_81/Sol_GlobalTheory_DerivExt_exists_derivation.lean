-- Prove2me | solution 1 for GlobalTheory.DerivExt.exists_derivation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T13:09:08.778489+00:00
-- url     : https://prove2.me/submissions/3883f92e-51ac-4d25-85a5-cacb785a0225

import Mathlib
import Definitions.hex_a1.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEulerContraction
import Definitions.hex_80.hex_b1.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_ExistsDerivationNonPthPower
import Theorems.hex_48.hex_9c.Thm_GlobalTheory_DerivExt_sec_spec
import Theorems.hex_3e.hex_ba.Thm_GlobalTheory_DerivExt_good_sSup
import Theorems.hex_61.hex_bb.Thm_GlobalTheory_DerivExt_exists_good
import Theorems.hex_30.hex_d6.Thm_GlobalTheory_Cartier_formOf_resForm
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_07.hex_d0.Thm_GlobalTheory_CechDR_SemiHom_comp
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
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
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_TopForm_formMap_dForm
import Theorems.hex_38.hex_d8.Thm_GlobalTheory_Twist_zfun_zpowSec
import Theorems.hex_99.hex_c5.Thm_GlobalTheory_Twist_zfun_zpull
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_27.hex_b5.Thm_GlobalTheory_cechAbAug_apply
import Theorems.hex_46.hex_e3.Thm_GlobalTheory_cechAbCubeMap_app_apply
import Theorems.hex_82.hex_57.Thm_GlobalTheory_cechAbHMap_id
import Theorems.hex_73.hex_ea.Thm_GlobalTheory_cechAbHZeroEquiv_symm_apply
import Theorems.hex_72.hex_b0.Thm_GlobalTheory_coh_disjointEquiv_apply
import Theorems.hex_45.hex_09.Thm_GlobalTheory_coh_sigmaEquiv_lof
import Theorems.hex_c9.hex_f6.Thm_GlobalTheory_interNumOn_id
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_a8.hex_a9.Thm_GlobalTheory_presheafCechHZeroEquiv_symm_apply
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
import Theorems.hex_78.hex_d6.Thm_GlobalTheory_topSelf_zero
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_13.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_good
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Cartier.formOf_resForm
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm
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
attribute [local simp] GlobalTheory.TopForm.formMap_dForm
attribute [local simp] GlobalTheory.Twist.zfun_zpowSec
attribute [local simp] GlobalTheory.Twist.zfun_zpull
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.cechAbAug_apply
attribute [local simp] GlobalTheory.cechAbCubeMap_app_apply
attribute [local simp] GlobalTheory.cechAbHMap_id
attribute [local simp] GlobalTheory.cechAbHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.coh.disjointEquiv_apply
attribute [local simp] GlobalTheory.coh.sigmaEquiv_lof
attribute [local simp] GlobalTheory.interNumOn_id
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.presheafCechHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply
attribute [local simp] GlobalTheory.topSelf_zero
attribute [local simp] P2M_GlobalTheory_SheafLES___map_026ec4bafb10
attribute [local simp] P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
attribute [local simp] P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
attribute [local simp] P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15


section
open GlobalTheory GlobalTheory.LogDR
namespace GlobalTheory.DerivExt
open TrivSqZeroExt
variable {K : Type} [Field K]
private theorem exists_inclusion_mul_eq_mul_inclusion_of_normal (p : ℕ) [Fact p.Prime] [CharP K p] (L : Subfield K)
    (s : L →+* TrivSqZeroExt K K) (hfst : ∀ a : L, (s a).fst = a) (x v : K) (hx : x ∉ L)
    (hxp : x ^ p ∈ L) (hs : s ⟨x ^ p, hxp⟩ = inl (x ^ p)) :
    ∃ R : Subring (TrivSqZeroExt K K), (∀ r ∈ R, r.fst = 0 → r = 0) ∧
      (∀ r ∈ R, r.fst ≠ 0 → ∃ t ∈ R, r * t = 1) ∧ (∀ a : L, s a ∈ R) ∧
      (inl x + inr v : TrivSqZeroExt K K) ∈ R := by
  classical
  have hp : p.Prime := Fact.out
  let c : L := ⟨x ^ p, hxp⟩
  let φ : Polynomial L →+* TrivSqZeroExt K K := Polynomial.eval₂RingHom s (inl x + inr v)
  let ev : Polynomial L →+* K := Polynomial.eval₂RingHom L.subtype x
  have hfstφ : ∀ P : Polynomial L, (φ P).fst = ev P := by
    intro P
    induction P using Polynomial.induction_on with
    | C a => simp [φ, ev, hfst]
    | add P Q hP hQ => simp only [map_add, fst_add, hP, hQ]
    | monomial n a _ =>
      simp [φ, ev, hfst, fst_pow]
  have hpow : (inl x + inr v : TrivSqZeroExt K K) ^ p = inl (x ^ p) := by
    ext
    · simp [fst_pow]
    · simp [snd_pow, CharP.cast_eq_zero K p]
  let m : Polynomial L := Polynomial.X ^ p - Polynomial.C c
  have hφm : φ m = 0 := by
    simp only [m, map_sub, map_pow, φ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
      Polynomial.eval₂_C]
    rw [hpow]
    simp only [c, hs, sub_self]
  have hevm : ev m = 0 := by
    simp [m, ev, c]
  have hirr : Irreducible m := by
    refine X_pow_sub_C_irreducible_of_prime hp (fun b hb => hx ?_)
    have hb' : (b : K) ^ p = x ^ p := by
      have := congrArg Subtype.val hb
      simpa [c] using this
    have : (b : K) = x := frobenius_inj K p (by simpa [frobenius_def] using hb')
    exact this ▸ b.2
  have hdvd : ∀ P : Polynomial L, ev P = 0 → m ∣ P := by
    intro P hP
    by_contra h
    obtain ⟨a, b, hab⟩ := (hirr.coprime_iff_not_dvd).2 h
    have := congrArg ev hab
    simp [map_add, map_mul, hevm, hP] at this
  refine ⟨φ.range, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨P, rfl⟩ h
    obtain ⟨Q, rfl⟩ := hdvd P (by rw [← hfstφ]; exact h)
    rw [map_mul, hφm, zero_mul]
  · rintro _ ⟨P, rfl⟩ h
    have hnd : ¬ m ∣ P := by
      rintro ⟨Q, rfl⟩
      exact h (by rw [hfstφ, map_mul, hevm, zero_mul])
    obtain ⟨a, b, hab⟩ := (hirr.coprime_iff_not_dvd).2 hnd
    refine ⟨φ b, ⟨b, rfl⟩, ?_⟩
    have := congrArg φ hab
    rw [map_add, map_mul, map_mul, hφm, mul_zero, zero_add, map_one] at this
    rw [mul_comm]; exact this
  · intro a
    exact ⟨Polynomial.C a, by simp [φ]⟩
  · exact ⟨Polynomial.X, by simp [φ]⟩
end GlobalTheory.DerivExt
end

set_option autoImplicit false
open GlobalTheory GlobalTheory.LogDR
open GlobalTheory GlobalTheory.DerivExt
open TrivSqZeroExt
variable {K : Type} [Field K]
namespace GlobalTheory.DerivExt
theorem _root_.solution (p : ℕ) [Fact p.Prime] [CharP K p] (f : K)
    (hf : ∀ g : K, f ≠ g ^ p) : ∃ D : Derivation ℤ K K, D f = 1 := by
  obtain ⟨R0, hR0⟩ := exists_good p f hf
  obtain ⟨M, -, hM⟩ := zorn_le_nonempty₀ {R | Good p f R}
    (fun c hc hch y hy => ⟨sSup c, (good_sSup p f c hc hch y hy).1, (good_sSup p f c hc hch y hy).2⟩)
    R0 hR0
  obtain ⟨h0, hpw, hinv, hf1⟩ := (show Good p f M from hM.1)
  have hall : ∀ a : K, a ∈ fieldOf M hinv := by
    intro x
    by_contra hx
    have hxp : x ^ p ∈ fieldOf M hinv := ⟨inl (x ^ p), hpw x, by simp⟩
    have hs : sec M h0 hinv ⟨x ^ p, hxp⟩ = inl (x ^ p) :=
      inj_of h0 (sec_spec M h0 hinv _).1 (hpw x) (by rw [(sec_spec M h0 hinv _).2]; simp)
    obtain ⟨R', h0', hinv', hsR', hxR'⟩ := exists_inclusion_mul_eq_mul_inclusion_of_normal p (fieldOf M hinv) (sec M h0 hinv)
      (fun a => (sec_spec M h0 hinv a).2) x 0 hx hxp hs
    have hle : M ≤ R' := by
      intro r hr
      have hmem : r.fst ∈ fieldOf M hinv := ⟨r, hr, rfl⟩
      have := inj_of h0 hr (sec_spec M h0 hinv ⟨r.fst, hmem⟩).1
        (by rw [(sec_spec M h0 hinv _).2])
      rw [this]
      exact hsR' _
    have hgood : Good p f R' := ⟨h0', fun g => hle (hpw g), hinv', hle hf1⟩
    have hR'M := hM.2 hgood hle
    exact hx ⟨_, hR'M hxR', by simp⟩
  let e : K →+* fieldOf M hinv :=
    { toFun := fun a => ⟨a, hall a⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let s' : K →+* TrivSqZeroExt K K := (sec M h0 hinv).comp e
  have hs'fst : ∀ a, (s' a).fst = a := fun a => (sec_spec M h0 hinv (e a)).2
  have hs'mem : ∀ a, s' a ∈ M := fun a => (sec_spec M h0 hinv (e a)).1
  let Dl : K →ₗ[ℤ] K :=
    { toFun := fun a => (s' a).snd
      map_add' := fun a b => by simp
      map_smul' := fun n a => by simp }
  refine ⟨Derivation.mk' Dl (fun a b => ?_), ?_⟩
  · simp [Dl, snd_mul, hs'fst, smul_eq_mul]
    ring
  · have : s' f = inl f + inr 1 := inj_of h0 (hs'mem f) hf1 (by simp [hs'fst])
    simp [Dl, this]
end GlobalTheory.DerivExt
