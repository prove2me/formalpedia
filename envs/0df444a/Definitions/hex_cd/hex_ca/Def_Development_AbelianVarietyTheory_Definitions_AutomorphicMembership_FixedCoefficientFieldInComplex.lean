-- Prove2me | Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T11:17:45.658054+00:00
-- url     : https://prove2.me/theorems/cdca9873-9c94-5fe4-a2c6-fc7f23edc625
-- title:
--   Fixed Coefficient Field In Complex
-- statement:
--   Definitions and structural lemmas for Fixed Coefficient Field In Complex, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/FixedCoefficientFieldInComplex.lean

import Mathlib
import Definitions.hex_9e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RootOfUnityEightQMemCoeffGaloisSubfield
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_93.hex_41.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CmCurveGoodOutsidePrimePremises_e87ddea43482082e
import Definitions.hex_a5.hex_a7.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_RootValueClassBasis
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b1.hex_1e.Thm_GlobalTheory_Mem_Pre_restRowsFiniteGroupCard_pos
import Theorems.hex_38.hex_fa.Thm_GlobalTheory_NT_heckeVal_eq_zero
import Theorems.hex_79.hex_fb.Thm_GlobalTheory_Published_IsGoodCMCurve_numberField
import Theorems.hex_3e.hex_50.Thm_ReciprocityTheory_Gal_exists_isFrob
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Host GlobalTheory.NT GlobalTheory.Published GlobalTheory.Mem.Chr
open scoped nonZeroDivisors IntermediateField
namespace GlobalTheory.Mem.Fld
section Ray
def IsRayField (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] (𝔮 : Ideal (𝓞 K)) :
    Prop :=
  IsAbelianGalois K L ∧
    (∀ 𝔭 : HeightOneSpectrum (𝓞 K), ¬ 𝔭.asIdeal ∣ 𝔮 → UnramIn L 𝔭) ∧
    Subgroup.closure {σ : L ≃ₐ[K] L | ∃ 𝔭 : HeightOneSpectrum (𝓞 K), ¬ 𝔭.asIdeal ∣ 𝔮 ∧ IsFrob L 𝔭 σ} = ⊤ ∧
    ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I 𝔮 →
      ((∀ χ : (L ≃ₐ[K] L) →* ℂˣ, heckeIdeal L χ I = 1) ↔
        ∃ α β : 𝓞 K, RayPair 𝔮 α β ∧ I * Ideal.span {β} = Ideal.span {α})
theorem rayField_iff : RayField ↔ ∀ (K : Type) [Field K] [NumberField K] (𝔮 : Ideal (𝓞 K)), 𝔮 ≠ ⊥ →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L), IsRayField K L 𝔮 := by
  refine forall₃_congr fun K _ _ => forall₂_congr fun 𝔮 _ => ?_
  constructor
  · rintro ⟨L, _, _, _, h, h'⟩
    exact ⟨L, _, inferInstance, _, h, h'⟩
  · rintro ⟨L, _, _, _, h, h'⟩
    exact ⟨L, _, inferInstance, _, h, h'⟩
variable {K L L' : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [Field L'] [NumberField L'] [Algebra K L']
omit [NumberField K] [NumberField L] [NumberField L'] in

theorem exists_prime_congr (e : L ≃ₐ[K] L') (𝔭 : Ideal (𝓞 K)) (σ : L ≃ₐ[K] L) (n : ℕ)
    (h : ∃ P : Ideal (𝓞 L), P.IsPrime ∧ P.LiesOver 𝔭 ∧ ∀ x : 𝓞 L, σ • x - x ^ n ∈ P) :
    ∃ P : Ideal (𝓞 L'), P.IsPrime ∧ P.LiesOver 𝔭 ∧ ∀ x : 𝓞 L', e.autCongr σ • x - x ^ n ∈ P := by
  obtain ⟨P, hP, hPo, hx⟩ := h
  let f : 𝓞 L' ≃ₐ[𝓞 K] 𝓞 L := RingOfIntegers.mapAlgEquiv e.symm
  refine ⟨P.comap f, inferInstance, inferInstance, fun x => ?_⟩
  have h1 : f (e.autCongr σ • x) = σ • f x := by
    apply RingOfIntegers.ext
    change e.symm (e (σ (e.symm x))) = σ (e.symm x)
    rw [e.symm_apply_apply]
  rw [Ideal.mem_comap, map_sub, map_pow, h1]
  exact hx _
omit [NumberField L] [NumberField L'] in

theorem isFrob_congr (e : L ≃ₐ[K] L') (𝔭 : HeightOneSpectrum (𝓞 K)) (σ : L ≃ₐ[K] L) :
    IsFrob L' 𝔭 (e.autCongr σ) ↔ IsFrob L 𝔭 σ := by
  refine ⟨fun h => ?_, exists_prime_congr e _ σ _⟩
  have h1 := exists_prime_congr e.symm _ _ _ h
  rwa [show e.symm.autCongr (e.autCongr σ) = σ from e.autCongr.symm_apply_apply σ] at h1
omit [NumberField K] [NumberField L] [NumberField L'] in

theorem inInertia_congr (e : L ≃ₐ[K] L') (𝔭 : HeightOneSpectrum (𝓞 K)) (σ : L ≃ₐ[K] L) :
    InInertia L' 𝔭 (e.autCongr σ) ↔ InInertia L 𝔭 σ := by
  constructor
  · intro h
    have h1 := exists_prime_congr e.symm 𝔭.asIdeal (e.autCongr σ) 1 (by simpa only [pow_one, InInertia] using h)
    rw [show e.symm.autCongr (e.autCongr σ) = σ from e.autCongr.symm_apply_apply σ] at h1
    simpa only [pow_one, InInertia] using h1
  · intro h
    simpa only [pow_one, InInertia] using exists_prime_congr e 𝔭.asIdeal σ 1 (by simpa only [pow_one, InInertia] using h)
theorem heckeVal_congr [IsGalois K L] [IsGalois K L'] (e : L ≃ₐ[K] L') (χ : (L' ≃ₐ[K] L') →* ℂˣ)
    (𝔭 : HeightOneSpectrum (𝓞 K)) : heckeVal L (χ.comp e.autCongr.toMonoidHom) 𝔭 = heckeVal L' χ 𝔭 := by
  by_cases h : ∀ τ, InInertia L' 𝔭 τ → χ τ = 1
  · obtain ⟨σ, hσ⟩ := exists_isFrob L 𝔭
    rw [heckeVal_eq L _ 𝔭 (fun τ hτ => h _ ((inInertia_congr e 𝔭 τ).2 hτ)) hσ,
      heckeVal_eq L' χ 𝔭 h ((isFrob_congr e 𝔭 σ).2 hσ)]
    rfl
  · rw [heckeVal_eq_zero L' χ 𝔭 h, heckeVal_eq_zero L _ 𝔭 fun h' => h fun τ hτ => ?_]
    obtain ⟨σ, rfl⟩ := e.autCongr.surjective τ
    exact h' σ ((inInertia_congr e 𝔭 σ).1 hτ)
theorem IsRayField.of_algEquiv {𝔮 : Ideal (𝓞 K)} (h : IsRayField K L 𝔮) (e : L ≃ₐ[K] L') : IsRayField K L' 𝔮 := by
  obtain ⟨hab, hun, hgen, hart⟩ := h
  have hab' : IsAbelianGalois K L' := IsAbelianGalois.of_algHom (e.symm : L' →ₐ[K] L)
  refine ⟨hab', fun 𝔭 h𝔭 τ hτ => ?_, ?_, fun I hI hc => ?_⟩
  · obtain ⟨σ, rfl⟩ := e.autCongr.surjective τ
    rw [hun 𝔭 h𝔭 σ ((inInertia_congr e 𝔭 σ).1 hτ), map_one]
  · rw [eq_top_iff, ← Subgroup.map_top_of_surjective e.autCongr.toMonoidHom e.autCongr.surjective, ← hgen,
      MonoidHom.map_closure]
    refine Subgroup.closure_mono ?_
    rintro _ ⟨σ, ⟨𝔭, h𝔭, hσ⟩, rfl⟩
    exact ⟨𝔭, h𝔭, (isFrob_congr e 𝔭 σ).2 hσ⟩
  · rw [← hart I hI hc]
    have key : ∀ χ : (L' ≃ₐ[K] L') →* ℂˣ, heckeIdeal L (χ.comp e.autCongr.toMonoidHom) I = heckeIdeal L' χ I :=
      fun χ => by simp only [heckeIdeal, heckeVal_congr]
    refine ⟨fun h χ => ?_, fun h χ => key χ ▸ h _⟩
    rw [← h (χ.comp e.autCongr.symm.toMonoidHom), ← key]
    congr 1
    exact MonoidHom.ext fun σ => (congrArg χ (e.autCongr.symm_apply_apply σ)).symm
theorem isRayField_rat_top : IsRayField ℚ ℚ ⊤ := by
  refine ⟨inferInstance, fun _ _ σ _ => Subsingleton.elim _ _, Subsingleton.elim _ _, fun I hI _ => ?_⟩
  refine iff_of_true (fun χ => ?_) ?_
  · rw [Subsingleton.elim χ 1]
    simp [heckeIdeal, heckeVal_one]
  · have : IsPrincipalIdealRing (𝓞 ℚ) :=
      IsPrincipalIdealRing.of_surjective (Rat.ringOfIntegersEquiv.symm : ℤ ≃+* 𝓞 ℚ).toRingHom
        Rat.ringOfIntegersEquiv.symm.surjective
    obtain ⟨a, rfl⟩ := (IsPrincipalIdealRing.principal I).principal
    have ha : a ≠ 0 := fun h => hI (by simp [h])
    have ha' : (a : ℚ) ≠ 0 := fun h => ha (RingOfIntegers.ext h)
    have hc : ∀ J : Ideal (𝓞 ℚ), IsCoprime J ⊤ := fun J => by
      rw [← Ideal.one_eq_top]; exact isCoprime_one_right
    rcases lt_or_gt_of_ne ha' with h | h
    · refine ⟨-a, 1, ⟨neg_ne_zero.2 ha, one_ne_zero, hc _, hc _, trivial, fun φ => ?_⟩, ?_⟩
      · simpa using h
      · simp [Ideal.span_singleton_neg]
    · refine ⟨a, 1, ⟨ha, one_ne_zero, hc _, hc _, trivial, fun φ => ?_⟩, ?_⟩
      · simpa using h
      · simp
end Ray
section Sub
abbrev rootOne (N : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / (N : ℕ))
def cycField (N : ℕ) : IntermediateField ℚ ℂ := ℚ⟮rootOne N⟯
theorem cycField_le_iff {N : ℕ} {M : IntermediateField ℚ ℂ} : cycField N ≤ M ↔ rootOne N ∈ M :=
  IntermediateField.adjoin_simple_le_iff
theorem mem_cycField {N : ℕ} (hN : N ≠ 0) {z : ℂ} (hz : z ^ N = 1) : z ∈ cycField N := by
  have : NeZero N := ⟨hN⟩
  obtain ⟨i, -, rfl⟩ := (Complex.isPrimitiveRoot_exp N hN).eq_pow_of_pow_eq_one hz
  exact pow_mem (IntermediateField.mem_adjoin_simple_self ℚ _) i
theorem cycField_mono {N N' : ℕ} (hN' : N' ≠ 0) (h : N ∣ N') : cycField N ≤ cycField N' :=
  cycField_le_iff.2 (mem_cycField hN'
    (((Complex.isPrimitiveRoot_exp N (ne_zero_of_dvd_ne_zero hN' h)).pow_eq_one_iff_dvd N').2 h))
variable {E : Type} [Field E] [NumberField E] (φ : E →+* ℂ)
def imField : IntermediateField ℚ ℂ := φ.toRatAlgHom.fieldRange
@[instance_reducible] def algOf (M : IntermediateField ℚ ℂ) (h : ∀ x, φ x ∈ M) : Algebra E M :=
  (φ.codRestrict M h).toAlgebra
def degOver (M : IntermediateField ℚ ℂ) (h : ∀ x, φ x ∈ M) : ℕ := letI := algOf φ M h; Module.finrank E M
def IsRayFieldIn (𝔮 : Ideal (𝓞 E)) (M : IntermediateField ℚ ℂ) : Prop :=
  ∃ (h : ∀ x, φ x ∈ M) (_ : NumberField M), letI := algOf φ M h; IsRayField E M 𝔮
variable {φ} in

theorem IsRayFieldIn.emb_mem {𝔮 : Ideal (𝓞 E)} {M : IntermediateField ℚ ℂ} (h : IsRayFieldIn φ 𝔮 M) (x : E) :
    φ x ∈ M := h.1 x
variable {φ} in

theorem IsRayFieldIn.numberField {𝔮 : Ideal (𝓞 E)} {M : IntermediateField ℚ ℂ} (h : IsRayFieldIn φ 𝔮 M) :
    NumberField M := h.2.1
theorem IsRayField.exists_isRayFieldIn {L : Type} [Field L] [NumberField L] [Algebra E L] {𝔮 : Ideal (𝓞 E)}
    (h : IsRayField E L 𝔮) : ∃ M, IsRayFieldIn φ 𝔮 M := by
  let := φ.toAlgebra
  let ψ : L →ₐ[E] ℂ := IsAlgClosed.lift
  have hm : ∀ x, φ x ∈ imField (ψ : L →+* ℂ) := fun x => ⟨algebraMap E L x, ψ.commutes x⟩
  let e₀ : L ≃ₐ[ℚ] imField (ψ : L →+* ℂ) := AlgEquiv.ofInjectiveField (ψ : L →+* ℂ).toRatAlgHom
  have : FiniteDimensional ℚ (imField (ψ : L →+* ℂ)) := e₀.toLinearEquiv.finiteDimensional
  have hN : NumberField (imField (ψ : L →+* ℂ)) := NumberField.of_module_finite ℚ _
  let := algOf φ _ hm
  exact ⟨_, hm, hN, h.of_algEquiv
    (AlgEquiv.ofRingEquiv (f := e₀.toRingEquiv) fun x => Subtype.ext (ψ.commutes x))⟩
theorem exists_isRayFieldIn (h : RayField) {𝔮 : Ideal (𝓞 E)} (h𝔮 : 𝔮 ≠ ⊥) : ∃ M, IsRayFieldIn φ 𝔮 M := by
  obtain ⟨L, _, _, _, hL⟩ := rayField_iff.1 h E 𝔮 h𝔮
  exact hL.exists_isRayFieldIn φ
example : ∃ M, IsRayFieldIn (algebraMap ℚ ℂ) ⊤ M := isRayField_rat_top.exists_isRayFieldIn _
variable (E) in

abbrev natIdeal (n : ℕ) : Ideal (𝓞 E) := Ideal.span {(n : 𝓞 E)}
variable (E) in

def powIdealElts (h : ℕ) : Set E :=
  {y | y ≠ 0 ∧ ∃ 𝔞 : FractionalIdeal (𝓞 E)⁰ E, FractionalIdeal.spanSingleton (𝓞 E)⁰ y = 𝔞 ^ h}
def kummerField (h : ℕ) : IntermediateField ℚ ℂ :=
  imField φ ⊔ cycField h ⊔ IntermediateField.adjoin ℚ {z | ∃ y ∈ powIdealElts E h, z ^ h = φ y}
theorem mem_kummerField {h : ℕ} {y : E} (hy : y ∈ powIdealElts E h) {z : ℂ} (hz : z ^ h = φ y) :
    z ∈ kummerField φ h :=
  (le_sup_right : _ ≤ kummerField φ h) (IntermediateField.subset_adjoin ℚ _ ⟨y, hy, hz⟩)
example : Complex.I ∈ kummerField φ 2 :=
  mem_kummerField φ (y := -1) ⟨by simp, 1, by
    rw [one_pow, ← FractionalIdeal.spanSingleton_one, FractionalIdeal.spanSingleton_eq_spanSingleton]
    exact ⟨-1, by simp⟩⟩ (by simp)
def valueSet (χ : HChar E) (s : ℝ) : Set ℂ := {z | ∃ v, χ.UnrAt v ∧ z = χ.valTw s v}
def valueField (χ : HChar E) (s : ℝ) : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (valueSet χ s)
end Sub
section Curve
def torsionCoords (W : WeierstrassCurve ℂ) (n : ℕ) : Set ℂ :=
  {z | ∃ (x y : ℂ) (h : W.toAffine.Nonsingular x y), n • WeierstrassCurve.Affine.Point.some x y h = 0 ∧ (z = x ∨ z = y)}
theorem torsionCoords_mono (W : WeierstrassCurve ℂ) {n n' : ℕ} (h : n ∣ n') :
    torsionCoords W n ⊆ torsionCoords W n' := by
  rintro z ⟨x, y, hxy, h0, hz⟩
  obtain ⟨k, rfl⟩ := h
  exact ⟨x, y, hxy, by rw [mul_comm, mul_smul, h0, smul_zero], hz⟩
example : Complex.I ∈ torsionCoords ⟨0, 0, 0, 1, 0⟩ 12 := by
  refine torsionCoords_mono _ (show 2 ∣ 12 by norm_num) ⟨Complex.I, 0, ?_, ?_, Or.inl rfl⟩
  · rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
    simp [pow_succ]
    norm_num
  · rw [two_smul]
    exact WeierstrassCurve.Affine.Point.add_self_of_Y_eq (by simp [WeierstrassCurve.Affine.negY])
def hilbertField (d : ℕ) (F : IntermediateField ℚ ℂ) : IntermediateField ℚ ℂ := ℚ⟮sqrtNegNat d⟯ ⊔ F
variable (d : ℕ) {F : IntermediateField ℚ ℂ} (A : WeierstrassCurve F)
def torsionField : IntermediateField ℚ ℂ :=
  hilbertField d F ⊔ IntermediateField.adjoin ℚ (torsionCoords (A.baseChange ℂ) 12)
def discField : IntermediateField ℚ ℂ :=
  torsionField d A ⊔ IntermediateField.adjoin ℚ {z : ℂ | z ^ 12 = (A.Δ : ℂ)}
end Curve
section TypeNorm
open GlobalTheory.IndefiniteRowSideFullHecke.RootValueClassBasis (ClassBasis)
variable {R : Ranks} (H : Host R)
def typeNorm (p q : ℕ) (γ : H.E) : H.E := ∏ g : Tau R, (H.sigmaOf g γ ^ p * H.sigmaOf g (H.conj γ) ^ q)
def kPsiField (b : ClassBasis H.E) (p q : ℕ) : IntermediateField ℚ ℂ :=
  imField H.φ₀ ⊔ cycField (classNumber H.E) ⊔
    IntermediateField.adjoin ℚ {z | ∃ i, z ^ b.h i = H.φ₀ (typeNorm H p q (b.γ i : H.E))}
end TypeNorm
abbrev Chars (P : Pre) : Type := HFrame P.host (fun j τ => (P.hc τ).e j)
def modulus (P : Pre) : ℕ := P.host.g 0 * P.host.g 1 * P.host.pde * P.host.pde'
def rootOrder (P : Pre) : ℕ := Nat.lcm P.restRowsFiniteGroupCard (3 ^ 4 * 5 ^ 4)
theorem rootOrder_ne_zero (P : Pre) : rootOrder P ≠ 0 := Nat.lcm_ne_zero P.restRowsFiniteGroupCard_pos.ne' (by norm_num)
structure FieldDat (P : Pre) where

  ray : IntermediateField ℚ ℂ
  isRay : IsRayFieldIn P.host.φ₀ (natIdeal P.host.E (modulus P)) ray

  jField : IntermediateField ℚ ℂ

  curve : WeierstrassCurve jField
  good : IsGoodCMCurve P.host.d jField curve

  basis : GlobalTheory.IndefiniteRowSideFullHecke.RootValueClassBasis.ClassBasis P.host.E
namespace FieldDat
variable {P : Pre} (D : FieldDat P)
instance rayNumberField : NumberField D.ray := D.isRay.numberField
def hstar : ℕ := degOver P.host.φ₀ D.ray D.isRay.emb_mem
def M : IntermediateField ℚ ℂ := torsionField P.host.d D.curve
def M' : IntermediateField ℚ ℂ := discField P.host.d D.curve
def V : IntermediateField ℚ ℂ := kummerField P.host.φ₀ D.hstar
def Om : IntermediateField ℚ ℂ := D.M' ⊔ D.ray ⊔ cycField (rootOrder P) ⊔ D.V
def KPsi (j : ℕ) : IntermediateField ℚ ℂ := kPsiField P.host D.basis (P.R.sigW j).1 (P.R.sigW j).2
theorem cycField_le_Om : cycField (rootOrder P) ≤ D.Om := le_sup_right.trans le_sup_left
example : rootOne 15 ∈ D.Om :=
  cycField_le_iff.1 ((cycField_mono (rootOrder_ne_zero P)
    ((show 15 ∣ 3 ^ 4 * 5 ^ 4 by norm_num).trans (Nat.dvd_lcm_right _ _))).trans D.cycField_le_Om)
end FieldDat
def rootsField (P : Pre) : IntermediateField ℚ ℂ :=
  cycField P.restRowsFiniteGroupCard ⊔ cycField (P.host.g 0 * (P.host.g 0 - 1)) ⊔ cycField (P.host.g 1 * (P.host.g 1 - 1)) ⊔
    cycField (3 ^ 4) ⊔ cycField (5 ^ 4)
def charField {P : Pre} (C : Chars P) : IntermediateField ℚ ℂ :=
  (⨆ j, valueField (C.mu0 j) 0) ⊔ valueField C.eta (1 / 2) ⊔ valueField C.del 0 ⊔ valueField C.del' 0 ⊔
    IntermediateField.adjoin ℚ {z | ∃ k a, z = ((C.W.om k a : ℂˣ) : ℂ)}
def listField {P : Pre} (D : FieldDat P) (C : Chars P) : IntermediateField ℚ ℂ :=
  imField P.host.φ₀ ⊔ D.M' ⊔ D.ray ⊔ rootsField P ⊔ charField C ⊔ ⨆ j ∈ Set.Icc 1 P.R.m, D.KPsi j
end GlobalTheory.Mem.Fld
namespace GlobalTheory.Mem.Base
open Fld
variable (B : Base)
def LLC : IntermediateField ℚ ℂ := imField B.embLL
def fixedCoefficientFieldInComplex : IntermediateField ℚ ℂ := B.LL0.map B.embLL.toRatAlgHom
def KsC : IntermediateField ℚ ℂ := B.Ks.map B.embLL.toRatAlgHom
def AutomorphicRingToComplex : B.LL0 →+* ℂ := B.embLL.comp B.LL0.val.toRingHom
def KstoC : B.Ks →+* ℂ := B.embLL.comp B.Ks.val.toRingHom
def KsEquiv : B.Ks ≃ₐ[ℚ] B.KsC := B.Ks.equivMap B.embLL.toRatAlgHom
instance numberField_KsC : NumberField B.KsC :=
  have : FiniteDimensional ℚ B.KsC := B.KsEquiv.toLinearEquiv.finiteDimensional
  NumberField.of_module_finite ℚ _
variable (D : FieldDat B.toPre) (C : Chars B.toPre) (c M : ℕ)
def RayInLL : Prop :=
  (∀ u, ∃ R, IsRayFieldIn B.host.φ₀ (natIdeal B.host.E (B.T u)) R ∧ R ≤ B.LLC) ∧
    ∃ R, IsRayFieldIn B.host.φ₀ (natIdeal B.host.E (B.host.g 0 * B.host.g 1)) R ∧ R ≤ B.LLC
def RayIn : Prop := D.ray ≤ B.KsC ∧ B.RayInLL
def CurveIn : Prop := D.M' ≤ B.KsC
def ValIn : Prop :=
  (∀ j, (C.mu0 j).ValuesIn 0 B.KstoC) ∧ C.eta.ValuesIn (1 / 2) B.KstoC ∧ C.del.ValuesIn 0 B.KstoC ∧
    C.del'.ValuesIn 0 B.KstoC ∧ (∀ k a, ((C.W.om k a : ℂˣ) : ℂ) ∈ B.KsC) ∧ C.chiPsi.ValuesIn 0 B.AutomorphicRingToComplex
def RootsIn : Prop :=
  rootOne (15 ^ c) ∈ B.fixedCoefficientFieldInComplex ∧ rootOne (B.host.pde ^ (2 * M)) ∈ B.fixedCoefficientFieldInComplex ∧ rootOne (B.host.pde' ^ (2 * M)) ∈ B.fixedCoefficientFieldInComplex
def KummerIn : Prop := ∀ j, 1 ≤ j → j ≤ B.R.m → D.KPsi j ≤ B.KsC
def KsLeOm : Prop := B.KsC ≤ D.Om
def KsExact : Prop := B.KsC = listField D C
def LowerOK : Prop := B.RayIn D ∧ B.CurveIn D ∧ B.ValIn C ∧ B.RootsIn c M ∧ B.KummerIn D
def FieldsOK : Prop := B.LowerOK D C c M ∧ B.KsLeOm D
variable {B D C c M}
namespace FieldsOK
variable (h : B.FieldsOK D C c M)
include h
end FieldsOK
end GlobalTheory.Mem.Base
end


