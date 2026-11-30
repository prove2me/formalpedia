-- Prove2me | Definitions.hex_8d.hex_c8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsIdealsPrimeToEqSpan_24d5071d8cd4efff
-- name    : P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsIdealsPrimeToEqSpan_24d5071d8cd4efff
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T09:05:48.62026+00:00
-- url     : https://prove2.me/theorems/8dc8189e-8ea4-4a18-a489-14676c2632bb
-- title:
--   Exists Ideals Prime To Eq Span
-- statement:
--   Definitions and structural lemmas for Exists Ideals Prime To Eq Span, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/ExistsIdealsPrimeToEqSpan.lean

import Mathlib
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_4f.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_RayPrincipalIdeals
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_f1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitOpenAndCongrOpen
import Definitions.hex_8d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIndexUnitIdlSup
import Definitions.hex_e6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DenseRangeUnits
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.IndefiniteRowSideFullHecke.RayPrincipalIdeals
open scoped nonZeroDivisors
namespace GlobalTheory.Published
def RayCharacterArtin : Prop :=
  ∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (𝔪 : Ideal (𝓞 F)), 𝔪 ≠ ⊥ → ∀ (A : Type) [CommGroup A] (f : idealsPrimeTo 𝔪 →* A),
    (∀ (x : 𝓞 F) (J : idealsPrimeTo 𝔪), x - 1 ∈ 𝔪 →
      (J.1 : FractionalIdeal (𝓞 F)⁰ F) = (Ideal.span {x} : Ideal (𝓞 F)) → f J = 1) →
    ∃ φ : G F Ω →* A,
      IsOpen (φ.ker : Set (G F Ω)) ∧
      (∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ 𝔪 → ∀ B : ValuationSubring Ω, IsPlaceOver B v →
        ∀ σ ∈ Ine (F := F) B, φ σ = 1) ∧
      (∀ (v : HeightOneSpectrum (𝓞 F)) (hv : ¬ v.asIdeal ∣ 𝔪) (B : ValuationSubring Ω), IsPlaceOver B v →
        ∀ σ : G F Ω, IsFrob B (normV v) σ → φ σ = f (primeElt 𝔪 v hv)) ∧
      (∀ (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) (𝔫 : Ideal (𝓞 F)), 𝔪 = v.asIdeal ^ n * 𝔫 → ¬ v.asIdeal ∣ 𝔫 →
        ∀ B : ValuationSubring Ω, IsPlaceOver B v → ∀ a : A,
          (∃ σ ∈ Ine (F := F) B, φ σ = a) ↔
            ∃ (x : 𝓞 F) (J : idealsPrimeTo 𝔪), x ∉ v.asIdeal ∧ x - 1 ∈ 𝔫 ∧
              (J.1 : FractionalIdeal (𝓞 F)⁰ F) = (Ideal.span {x} : Ideal (𝓞 F)) ∧ f J = a) ∧
      (∀ φ' : G F Ω →* A, IsOpen (φ'.ker : Set (G F Ω)) →
        (∀ (v : HeightOneSpectrum (𝓞 F)) (hv : ¬ v.asIdeal ∣ 𝔪) (B : ValuationSubring Ω), IsPlaceOver B v →
          ∀ σ : G F Ω, IsFrob B (normV v) σ → φ' σ = f (primeElt 𝔪 v hv)) → φ' = φ)
end GlobalTheory.Published
namespace GlobalTheory.RayChar
open Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.HeckeGal GlobalTheory.Mem.Chr GlobalTheory.Mem.UnitIndex GlobalTheory.Idele WithZero
variable {E : Type} [Field E] [NumberField E]
abbrev ex (𝔪 : Ideal (𝓞 E)) (v : HeightOneSpectrum (𝓞 E)) : ℤ :=
  FractionalIdeal.count E v (𝔪 : FractionalIdeal (𝓞 E)⁰ E)
abbrev at' (v : HeightOneSpectrum (𝓞 E)) (x : 𝓞 E) : v.adicCompletion E :=
  algebraMap E (v.adicCompletion E) (algebraMap (𝓞 E) E x)
abbrev cmp (a : Ideles E) (v : HeightOneSpectrum (𝓞 E)) : v.adicCompletion E := (a : AdeleRing (𝓞 E) E).2 v
theorem cmp_mul (a b : Ideles E) (v : HeightOneSpectrum (𝓞 E)) : cmp (a * b) v = cmp a v * cmp b v := rfl
theorem cmp_inv (a : Ideles E) (v : HeightOneSpectrum (𝓞 E)) : cmp a⁻¹ v = (cmp a v)⁻¹ :=
  eq_inv_of_mul_eq_one_right (congrArg (fun z : AdeleRing (𝓞 E) E => z.2 v) a.mul_inv)
def congrIdl (𝔪 : Ideal (𝓞 E)) : Subgroup (Ideles E) where
  carrier := {a | ∀ v : HeightOneSpectrum (𝓞 E), v.asIdeal ∣ 𝔪 →
    Valued.v (cmp a v) = 1 ∧ Valued.v (cmp a v - 1) ≤ exp (-ex 𝔪 v)}
  one_mem' := fun v _ => by
    have : cmp (1 : Ideles E) v = 1 := rfl
    simp [this]
  mul_mem' := fun {a b} ha hb v hv => by
    refine ⟨by rw [cmp_mul, map_mul, (ha v hv).1, (hb v hv).1, one_mul], ?_⟩
    have e : cmp (a * b) v - 1 = cmp a v * (cmp b v - 1) + (cmp a v - 1) := by rw [cmp_mul]; ring
    rw [e]
    exact Valuation.map_add_le _ (by rw [map_mul, (ha v hv).1, one_mul]; exact (hb v hv).2) (ha v hv).2
  inv_mem' := fun {a} ha v hv => by
    have h0 : cmp a v ≠ 0 := fun h => by simpa [h] using (ha v hv).1
    refine ⟨by rw [cmp_inv, map_inv₀, (ha v hv).1, inv_one], ?_⟩
    have e : cmp a⁻¹ v - 1 = -((cmp a v)⁻¹ * (cmp a v - 1)) := by rw [cmp_inv]; field_simp; ring
    rw [e, Valuation.map_neg, map_mul, map_inv₀, (ha v hv).1, inv_one, one_mul]
    exact (ha v hv).2
def idl : Ideles E →* (FractionalIdeal (𝓞 E)⁰ E)ˣ := ((idealHom E).comp (finIdele E)).toHomUnits
theorem valued_cmp (a : Ideles E) (v : HeightOneSpectrum (𝓞 E)) :
    Valued.v (cmp a v) = exp (-FractionalIdeal.count E v (idl a : FractionalIdeal (𝓞 E)⁰ E)) := by
  have : (idl a : FractionalIdeal (𝓞 E)⁰ E) = idealOf (finIdele E a) := rfl
  rw [this, count_idealOf]
  exact valued_idele (finIdele E a) v
def idlPrime (𝔪 : Ideal (𝓞 E)) : congrIdl 𝔪 →* idealsPrimeTo 𝔪 :=
  (idl.comp (congrIdl 𝔪).subtype).codRestrict _ fun a v hv => by
    have := (valued_cmp a.1 v).symm.trans (a.2 v hv).1
    rwa [← exp_zero, exp_inj, neg_eq_zero] at this
theorem ne_zero_of_eq_span {J : (FractionalIdeal (𝓞 E)⁰ E)ˣ} {x : 𝓞 E}
    (h : (J : FractionalIdeal (𝓞 E)⁰ E) = (Ideal.span {x} : Ideal (𝓞 E))) : (x : E) ≠ 0 := fun h0 => by
  have hx : x = 0 := by exact_mod_cast h0
  exact J.ne_zero (by rw [h, hx]; simp)
variable {A : Type} [CommGroup A]
section Values
variable {𝔪 : Ideal (𝓞 E)} {f : idealsPrimeTo 𝔪 →* A} {ψ : Ideles E →* A}
end Values
end GlobalTheory.RayChar
namespace GlobalTheory.Published
open Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.HeckeGal GlobalTheory.Mem.Chr GlobalTheory.RayChar
theorem kills_of_rayPrincipal {F : Type} [Field F] [NumberField F] [IsTotallyComplex F] {𝔪 : Ideal (𝓞 F)}
    {A : Type} [CommGroup A] (f : idealsPrimeTo 𝔪 →* A) (hf : ∀ J : idealsPrimeTo 𝔪, J.1 ∈ rayPrincipal 𝔪 → f J = 1)
    (x : 𝓞 F) (J : idealsPrimeTo 𝔪) (hx : x - 1 ∈ 𝔪)
    (hJ : (J.1 : FractionalIdeal (𝓞 F)⁰ F) = (Ideal.span {x} : Ideal (𝓞 F))) : f J = 1 := by
  have h0 := ne_zero_of_eq_span hJ
  refine hf J ⟨Units.mk0 (x : F) h0, ⟨x, 1, ⟨fun h => h0 (by simp [h]), one_ne_zero,
    Ideal.isCoprime_iff_exists.2 ⟨x, Ideal.mem_span_singleton_self x, _, 𝔪.neg_mem hx, by ring⟩,
    by simp [← Ideal.one_eq_top, isCoprime_one_left], hx, fun φ => ?_⟩, by simp⟩, Units.ext ?_⟩
  · exact absurd (ComplexEmbedding.isReal_iff.2 (RingHom.ext fun y => Complex.conj_ofReal (φ y)))
      (IsTotallyComplex.complexEmbedding_not_isReal (Complex.ofRealHom.comp φ))
  · rw [coe_toPrincipalIdeal, hJ, FractionalIdeal.coeIdeal_span_singleton]
    rfl
example {F : Type} [Field F] [NumberField F] [IsTotallyComplex F] (𝔪 : Ideal (𝓞 F)) (x : 𝓞 F) (J : idealsPrimeTo 𝔪)
    (hx : x - 1 ∈ 𝔪) (hJ : (J.1 : FractionalIdeal (𝓞 F)⁰ F) = (Ideal.span {x} : Ideal (𝓞 F))) :
    (QuotientGroup.mk J : RayClassGroup 𝔪) = 1 :=
  kills_of_rayPrincipal (A := RayClassGroup 𝔪) (QuotientGroup.mk' ((rayPrincipal 𝔪).subgroupOf (idealsPrimeTo 𝔪)))
    (fun I h => (QuotientGroup.eq_one_iff I).2 h) x J hx hJ
end GlobalTheory.Published
end


