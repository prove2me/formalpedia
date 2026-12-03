-- Prove2me | Definitions.hex_b2.hex_7b.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_ExtWEx
-- name    : Formalism_LocalToGlobal_GroupLattices_PerfectRings_ExtWEx
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T05:29:50.126036+00:00
-- url     : https://prove2.me/theorems/b27bf895-f867-53e7-adf1-1ef68e30beaa
-- title:
--   Ext WEx
-- statement:
--   Definitions and structural lemmas for Ext WEx, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PerfectRings/ExtWEx.lean

import Definitions.hex_64.hex_8b.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_CharZeroWittQuadratic
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_80.hex_dc.Thm_Formalism_L2_G_embL_val
import Theorems.hex_50.hex_04.Thm_Formalism_L2_G_embO_val
import Theorems.hex_31.hex_e1.Thm_Formalism_L2_G_isUnit_embO
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
namespace Formalism.L2.G
open Formalism.MainNotions.G IsLocalRing IntermediateField NumberField IsDedekindDomain
variable {p : ℕ} [hp : Fact p.Prime] {n : ℕ} {LL : Type} [Field LL] [NumberField LL]
theorem dvd_of_mem {R : Type*} [CommRing R] (I : Ideal R) (hI : I ≠ ⊤) {q M : ℕ} (hq : q.Prime) (h1 : (q : R) ∈ I)
    (h2 : (M : R) ∈ I) : q ∣ M := by
  by_contra h
  have hc : Nat.Coprime q M := (Nat.Prime.coprime_iff_not_dvd hq).2 h
  have hb := Nat.gcd_eq_gcd_ab q M
  simp only [hc.gcd_eq_one, Nat.cast_one] at hb
  apply hI
  rw [Ideal.eq_top_iff_one]
  have e : (1 : R) = (q : R) * ((Nat.gcdA q M : ℤ) : R) + (M : R) * ((Nat.gcdB q M : ℤ) : R) := by
    have := congrArg (fun z : ℤ => (z : R)) hb
    push_cast at this
    exact this
  rw [e]
  exact I.add_mem (I.mul_mem_right _ h1) (I.mul_mem_right _ h2)
theorem p_inv_not_integral : ¬ IsIntegral (OO p n) ((p : Om p n)⁻¹) := by
  intro h
  have hK : IsIntegral (OO p n) ((p : KO p n)⁻¹) := by
    have e : ((p : Om p n)⁻¹) = IsScalarTower.toAlgHom (OO p n) (KO p n) (Om p n) ((p : KO p n)⁻¹) := by
      simp
    rw [e] at h
    exact (isIntegral_algHom_iff _ (algebraMap (KO p n) (Om p n)).injective).1 h
  let y : OL p n (KO p n) := ⟨(p : KO p n)⁻¹, hK⟩
  have hp0 : (p : KO p n) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hu : IsUnit (algebraMap (OO p n) (OL p n (KO p n)) (p : OO p n)) := by
    have h1 : algebraMap (OO p n) (OL p n (KO p n)) (p : OO p n) * y = 1 := by
      apply Subtype.ext
      simp [y, hp0]
    exact ⟨⟨_, y, h1, by rw [mul_comm]; exact h1⟩, rfl⟩
  have hmem : (p : OO p n) ∈ maximalIdeal (OO p n) := by
    have hw := wU_mem_max (p := p) (n := n)
    have e : (p : OO p n) = wU p n * wU p n := by
      ext <;> simp [wU]
    rw [e]
    exact Ideal.mul_mem_left _ _ hw
  rw [← under_max (p := p) (n := n) (KO p n), Ideal.mem_comap] at hmem
  exact (IsLocalRing.mem_maximalIdeal _).1 hmem hu
theorem inv_integral (τ : LL →+* Om p n) {d : 𝓞 LL} (hd : d ∉ placeIdeal τ) :
    IsIntegral (OO p n) (τ (d : LL))⁻¹ := by
  obtain ⟨u, hu⟩ := isUnit_embO (τ := τ) hd
  have hint : IsIntegral (OO p n) (((u⁻¹ : (Ot τ)ˣ) : Ot τ) : Lt τ) := ((u⁻¹ : (Ot τ)ˣ) : Ot τ).2
  have hint' : IsIntegral (OO p n) ((((u⁻¹ : (Ot τ)ˣ) : Ot τ) : Lt τ) : Om p n) :=
    hint.map ((Lt τ).val.restrictScalars (OO p n))
  have hval : (((u : Ot τ) : Lt τ) : Om p n) = τ (d : LL) := by
    rw [hu, embO_val, embL_val]
  have hmul : (((u : Ot τ) : Lt τ) : Om p n) * ((((u⁻¹ : (Ot τ)ˣ) : Ot τ) : Lt τ) : Om p n) = 1 := by
    rw [← IntermediateField.coe_mul, ← Subalgebra.coe_mul, u.mul_inv]
    simp
  rw [hval] at hmul
  rw [← eq_inv_of_mul_eq_one_right hmul]
  exact hint'
theorem exists_emb (w : HeightOneSpectrum (𝓞 LL)) (hw : (p : 𝓞 LL) ∈ w.asIdeal) :
    ∃ τ : LL →+* Om p n, placeOf τ = w := by
  classical
  haveI : CharZero (Om p n) :=
    charZero_of_injective_algebraMap (algebraMap (KO p n) (Om p n)).injective
  by_contra hno
  push_neg at hno
  let τ0 : LL →ₐ[ℚ] Om p n := IsAlgClosed.lift

  have hav : ¬ ((w.asIdeal : Set (𝓞 LL)) ⊆ ⋃ σ ∈ ((Finset.univ : Finset (LL →ₐ[ℚ] Om p n)) :
      Set (LL →ₐ[ℚ] Om p n)), ((placeIdeal σ.toRingHom : Ideal (𝓞 LL)) : Set (𝓞 LL))) := by
    intro hsub
    obtain ⟨σ, _, hle⟩ := (Ideal.subset_union_prime (s := Finset.univ)
      (f := fun σ : LL →ₐ[ℚ] Om p n => placeIdeal σ.toRingHom) τ0 τ0
      (fun σ _ _ _ => (placeOf σ.toRingHom).isPrime)).1 hsub
    apply hno σ.toRingHom
    apply HeightOneSpectrum.ext
    exact ((w.isMaximal).eq_of_le (placeOf σ.toRingHom).isPrime.ne_top hle).symm
  obtain ⟨e, hew, hen⟩ : ∃ e ∈ w.asIdeal, ∀ σ : LL →ₐ[ℚ] Om p n, e ∉ placeIdeal σ.toRingHom := by
    by_contra h
    push_neg at h
    exact hav (fun x hx => by
      obtain ⟨σ, hσ⟩ := h x hx
      exact Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_univ σ)) hσ)

  have hint : IsIntegral (OO p n) (∏ σ : LL →ₐ[ℚ] Om p n, (σ (e : LL))⁻¹) := by
    have := (integralClosure (OO p n) (Om p n)).prod_mem (t := Finset.univ) (fun (σ : LL →ₐ[ℚ] Om p n) _ =>
      (show (σ (e : LL))⁻¹ ∈ integralClosure (OO p n) (Om p n) from
        inv_integral σ.toRingHom (hen σ)))
    exact this
  set Nz : ℤ := Algebra.norm ℤ e with hNz
  have hN_eq : (∏ σ : LL →ₐ[ℚ] Om p n, (σ (e : LL))⁻¹) = ((Nz : Om p n))⁻¹ := by
    rw [Finset.prod_inv_distrib, ← Algebra.norm_eq_prod_embeddings ℚ (Om p n) (e : LL),
      ← Algebra.coe_norm_int e, map_intCast]
  have he0 : e ≠ 0 := fun h => hen τ0 (h ▸ (placeIdeal τ0.toRingHom).zero_mem)
  have hN0 : Nz ≠ 0 := by
    rw [hNz, Ne, Algebra.norm_eq_zero_iff]
    exact he0

  have hmemN : ((Nz : ℤ) : 𝓞 LL) ∈ w.asIdeal := by
    have hd := Algebra.dvd_algebraMap_intNorm_self ℤ (𝓞 LL) e
    rw [Algebra.intNorm_eq_norm] at hd
    obtain ⟨c, hc⟩ := hd
    have h1 : algebraMap ℤ (𝓞 LL) Nz ∈ w.asIdeal := by
      rw [hNz, hc]
      exact Ideal.mul_mem_right _ _ hew
    simpa only [algebraMap_int_eq, eq_intCast] using h1
  have hNabs : ((Nz.natAbs : ℕ) : 𝓞 LL) ∈ w.asIdeal := by
    rcases Int.natAbs_eq Nz with h | h
    · rw [h, Int.cast_natCast] at hmemN
      exact hmemN
    · rw [h] at hmemN
      have := w.asIdeal.neg_mem hmemN
      rwa [Int.cast_neg, neg_neg, Int.cast_natCast] at this
  have hdvd : p ∣ Nz.natAbs := dvd_of_mem w.asIdeal w.isPrime.ne_top hp.out hw hNabs
  obtain ⟨m, hm⟩ := Int.ofNat_dvd_left.2 hdvd
  have hm0 : (m : Om p n) ≠ 0 := by
    have : m ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hm
      exact hN0 hm
    exact_mod_cast this
  have hp0 : (p : Om p n) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have key : ((p : Om p n))⁻¹ = (m : Om p n) * ((Nz : Om p n))⁻¹ := by
    rw [hm]
    push_cast
    field_simp
  apply p_inv_not_integral (p := p) (n := n)
  rw [key]
  have hmI : IsIntegral (OO p n) ((m : ℤ) : Om p n) := (integralClosure (OO p n) (Om p n)).intCast_mem m
  exact hmI.mul (hN_eq ▸ hint)
def tauAt (p : ℕ) [Fact p.Prime] (n : ℕ) (w : HeightOneSpectrum (𝓞 LL)) (hw : (p : 𝓞 LL) ∈ w.asIdeal) :
    LL →+* Om p n := (exists_emb (p := p) (n := n) w hw).choose
end Formalism.L2.G


