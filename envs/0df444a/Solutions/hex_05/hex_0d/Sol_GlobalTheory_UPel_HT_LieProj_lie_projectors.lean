-- Prove2me | solution 1 for GlobalTheory.UPel.HT.LieProj.lie_projectors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T05:21:30.820807+00:00
-- url     : https://prove2.me/submissions/94878696-af42-4961-a205-dab117441aad

import Mathlib
import Definitions.hex_73.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Uniformised
import Definitions.hex_71.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieRepresentationSpectralProjectors
import Theorems.hex_88.hex_5b.Thm_GlobalTheory_UPel_HT_LieProj_spectral
import Theorems.hex_76.hex_db.Thm_GlobalTheory_UPel_HT_LieProj_exists_mul_eq_nat
import Theorems.hex_8f.hex_77.Thm_GlobalTheory_UPel_HT_LieProj_extend
import Theorems.hex_5d.hex_35.Thm_GlobalTheory_UPel_HT_LieProj_idem_eq_zero
import Theorems.hex_bf.hex_4c.Thm_GlobalTheory_AlgChart_restr_source
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_aa.hex_27.Thm_GlobalTheory_Descent_linearIndependent_iff
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_TopForm_formMap_dForm
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_6b.hex_88.Thm_ReciprocityTheory_AnForm_R_WData_image
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AlgChart.restr_source
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.ProjSpace.ptEquiv_mk
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.TopForm.formMap_dForm
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15



set_option autoImplicit false
open NumberField Polynomial
open scoped Matrix
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PELU
open scoped Matrix
open GlobalTheory.UPel.HT
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.LieProj
namespace GlobalTheory.UPel.HT.LieProj
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (R : Type) [CommRing R] (b : Base D R) (σ : R →+* ℂ) (ρ : D.O →+* Matrix (Fin D.g) (Fin D.g) ℂ), b.IsType σ ρ → ∃ E : Fin D.a → Matrix (Fin D.g) (Fin D.g) ℂ, (∀ i, E i * E i = E i) ∧ (∀ i, (E i).trace = (D.m : ℂ)) ∧ (∀ i c, ρ (algebraMap (𝓞 D.F) D.O c) * E i = σ (b.t i c) • E i) ∧ (∀ i c, E i * ρ (algebraMap (𝓞 D.F) D.O c) = σ (b.t i c) • E i) ∧ (2 * σ b.ρ - D.tr) • ∑ i, E i = ρ (algebraMap (𝓞 D.F) D.O D.ω) - ((D.tr : ℂ) - σ b.ρ) • (1 : Matrix (Fin D.g) (Fin D.g) ℂ) := by
  intro p _ D R _ b σ ρ hT
  classical
  obtain ⟨Φ, hΦ⟩ := extend (ρ.comp (algebraMap (𝓞 D.F) D.O))
  obtain ⟨E, hidem, hsum, hl, hr⟩ := spectral D.F D.g Φ
  have hΦ' : ∀ c : 𝓞 D.F, ρ (algebraMap (𝓞 D.F) D.O c) = Φ (c : D.F) := fun c => (hΦ c).symm
  set lam : ℂ := σ b.ρ with hlam
  have hinj : ∀ i, Function.Injective (σ.comp (b.t i)) := by
    intro i
    refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
    by_contra h0
    obtain ⟨y, N, hN, hy⟩ := exists_mul_eq_nat h0
    have := congrArg (σ.comp (b.t i)) hy
    rw [map_mul, hx, zero_mul, map_natCast] at this
    exact hN (by exact_mod_cast this.symm)
  let τ : Fin D.a → (D.F →+* ℂ) := fun i => IsFractionRing.lift (hinj i)
  have hτ : ∀ i (c : 𝓞 D.F), τ i (c : D.F) = σ (b.t i c) := fun i c =>
    IsFractionRing.lift_algebraMap (hinj i) c
  have hτinj : Function.Injective τ := by
    intro i j hij
    by_contra hne
    have hle : Ideal.span (Set.range fun x => b.t i x - b.t j x) ≤ RingHom.ker σ := by
      rw [Ideal.span_le]
      rintro _ ⟨x, rfl⟩
      simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub]
      rw [← hτ, ← hτ, hij, sub_self]
    have h1 : (1 : R) ∈ RingHom.ker σ := hle (by rw [b.comax i j hne]; exact Submodule.mem_top)
    rw [RingHom.mem_ker, map_one] at h1
    exact one_ne_zero h1
  have hroot : lam ^ 2 - D.tr * lam + D.nm = 0 := by
    have := congrArg σ b.ρ_root
    simpa using this
  have hnreal : (starRingEnd ℂ) lam ≠ lam := by
    intro h
    have hr := Complex.conj_eq_iff_re.mp h
    rw [← hr] at hroot
    have h2 : (lam.re) ^ 2 - D.tr * lam.re + D.nm = 0 := by exact_mod_cast hroot
    have h3 : ((D.tr : ℝ)) ^ 2 - 4 * D.nm < 0 := by exact_mod_cast D.disc_neg
    nlinarith [sq_nonneg (2 * lam.re - D.tr)]
  have hω : ∀ τ' : D.F →+* ℂ, (τ' (D.ω : D.F)) ^ 2 - D.tr * τ' (D.ω : D.F) + D.nm = 0 := by
    intro τ'
    have h0 : D.ω ^ 2 - (D.tr : 𝓞 D.F) * D.ω + (D.nm : 𝓞 D.F) = 0 := by
      rw [← D.tr_eq, ← D.nm_eq]; ring
    have := congrArg (τ'.comp (algebraMap (𝓞 D.F) D.F)) h0
    simp only [map_sub, map_add, map_mul, map_pow, map_intCast, map_zero] at this
    exact this
  have hτω : ∀ i, τ i (D.ω : D.F) = lam := fun i => by rw [hτ, b.t_ω]
  have hexp : ∀ x : D.F, Φ x = ∑ τ', τ' x • E τ' := by
    intro x
    rw [← mul_one (Φ x), ← hsum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun τ' _ => hl τ' x
  set I := Finset.univ.image τ with hIdef
  set J := Finset.univ.image (fun i => (starRingEnd ℂ).comp (τ i)) with hJdef
  have hJinj : Function.Injective fun i => (starRingEnd ℂ).comp (τ i) := by
    intro i j h
    apply hτinj
    ext x
    have := congrArg (fun f : D.F →+* ℂ => (starRingEnd ℂ) (f x)) h
    simpa using this
  have hnJ : ∀ τ' : D.F →+* ℂ, τ' (D.ω : D.F) = lam → τ' ∉ J := by
    intro τ' hω' hm
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm
    have := congrArg (fun f : D.F →+* ℂ => f (D.ω : D.F)) hj
    simp only [RingHom.comp_apply, hτω, hω'] at this
    exact hnreal this
  let coef : (D.F →+* ℂ) → ℂ := fun τ' => (D.m : ℂ) * ((if τ' ∈ I then 1 else 0) +
    (if τ' (D.ω : D.F) = lam then 0 else (D.n : ℂ)) - (if τ' ∈ J then 1 else 0))
  have hdiff : ∀ c : 𝓞 D.F, ∑ τ', ((E τ').trace - coef τ') * τ' (c : D.F) = 0 := by
    intro c
    have h1 := hT c
    have hI : ∑ i, σ (b.t i c) = ∑ τ', (if τ' ∈ I then τ' (c : D.F) else 0) := by
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_image (fun i _ j _ h => hτinj h)]
      exact Finset.sum_congr rfl fun i _ => (hτ i c).symm
    have hJ : ∑ i, (starRingEnd ℂ) (σ (b.t i c)) = ∑ τ', (if τ' ∈ J then τ' (c : D.F) else 0) := by
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_image (fun i _ j _ h => hJinj h)]
      exact Finset.sum_congr rfl fun i _ => by simp [hτ i c]
    rw [hI, hJ, Finset.sum_filter, hΦ', hexp, Matrix.trace_sum] at h1
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, ← sub_eq_zero,
      ← Finset.sum_sub_distrib] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun τ' _ => ?_
    simp only [coef, Matrix.trace_smul, smul_eq_mul]
    split_ifs <;> first | ring1 | (exfalso; tauto)
  have hlin := (linearIndependent_monoidHom (𝓞 D.F) ℂ).comp
    (fun τ' : D.F →+* ℂ => ((τ'.comp (algebraMap (𝓞 D.F) D.F)).toMonoidHom : 𝓞 D.F →* ℂ)) (by
      intro a a' h
      apply IsLocalization.ringHom_ext (nonZeroDivisors (𝓞 D.F))
      ext x
      exact DFunLike.congr_fun h x)
  have hcoef : ∀ τ', (E τ').trace - coef τ' = 0 := by
    refine Fintype.linearIndependent_iff.mp hlin _ ?_
    funext c
    rw [Finset.sum_apply]
    simpa using hdiff c
  have hmτ : ∀ i, (E (τ i)).trace = D.m := by
    intro i
    have h := hcoef (τ i)
    have h1 : τ i ∈ I := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    simp only [coef, h1, hτω i, hnJ (τ i) (hτω i), if_true, if_false] at h
    linear_combination h
  have hzero : ∀ τ', τ' ∉ I → τ' (D.ω : D.F) = lam → E τ' = 0 := by
    intro τ' hI' hω'
    refine idem_eq_zero (hidem τ') ?_
    have h := hcoef τ'
    simp only [coef, hI', hω', hnJ τ' hω', if_true, if_false] at h
    linear_combination h
  refine ⟨fun i => E (τ i), fun i => hidem _, hmτ, fun i c => ?_, fun i c => ?_, ?_⟩
  · rw [hΦ', hl, hτ]
  · rw [hΦ', hr, hτ]
  · have hL : ∑ i, E (τ i) = ∑ τ', (if τ' ∈ I then E τ' else 0) := by
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_image (fun i _ j _ h => hτinj h)]
    have h1 : ((D.tr : ℂ) - lam) • (1 : Matrix (Fin D.g) (Fin D.g) ℂ) = ∑ τ', ((D.tr : ℂ) - lam) • E τ' := by
      rw [← hsum, Finset.smul_sum]
    rw [hL, h1, hΦ', hexp, ← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun τ' _ => ?_
    by_cases hI' : τ' ∈ I
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hI'
      rw [if_pos hI', ← sub_smul, hτω i]
      congr 1
      ring
    · rw [if_neg hI', smul_zero]
      by_cases hω' : τ' (D.ω : D.F) = lam
      · rw [hzero τ' hI' hω', smul_zero, smul_zero, sub_zero]
      · have hq : (τ' (D.ω : D.F) - lam) * (τ' (D.ω : D.F) - ((D.tr : ℂ) - lam)) = 0 := by
          linear_combination hω τ' - hroot
        have h2 := sub_eq_zero.mp ((mul_eq_zero.mp hq).resolve_left (sub_ne_zero.mpr hω'))
        rw [← sub_smul, h2, sub_self, zero_smul]
end GlobalTheory.UPel.HT.LieProj
