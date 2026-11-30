-- Prove2me | solution 1 for GlobalTheory.NewPrime.LocalRing.exists_finite_local_ring
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:36:21.329134+00:00
-- url     : https://prove2.me/submissions/c7ce85d1-9a5c-47bb-807f-d7d636b6e78c

import Mathlib
import Definitions.hex_a1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VecPairApply
import Definitions.hex_78.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFiniteLocalRingPolyDividesVarPow
import Theorems.hex_ab.hex_7d.Thm_GlobalTheory_NewPrime_LocalRing_isUnit_of_map_ne_zero
import Theorems.hex_9f.hex_92.Thm_GlobalTheory_NewPrime_LocalRing_adjoinRoot_eq_zero
import Theorems.hex_9d.hex_9a.Thm_GlobalTheory_NewPrime_LocalRing_exists_point
import Theorems.hex_80.hex_97.Thm_GlobalTheory_NewPrime_LocalRing_exists_lift
import Theorems.hex_9c.hex_e9.Thm_GlobalTheory_NewPrime_LocalRing_exists_truncation
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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


section
open Polynomial
namespace GlobalTheory.NewPrime.LocalRing
private theorem finite_adjoinRoot_of_monic {R : Type} [CommRing R] [Finite R] {g : R[X]}
    (hg : g.Monic) : Finite (AdjoinRoot g) := by
  haveI := (AdjoinRoot.powerBasis' hg).finite
  exact Module.finite_of_finite R
end GlobalTheory.NewPrime.LocalRing
end

set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.NewPrime GlobalTheory.NewPrime.LocalRing
namespace GlobalTheory.NewPrime.LocalRing
theorem _root_.solution (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Finite (IsLocalRing.ResidueField O)] (l : O) (e w : ℕ) (ι : Type) [Fintype ι] (K : Set ι)
    (F : MvPolynomial ι O) (hl : IsDiscreteValuationRing.addVal O l = e)
    (hF : ∃ m : ι →₀ ℕ, m.degree < w + 1 ∧ (∀ q ∈ K, m q = 0) ∧ IsUnit (F.coeff m)) :
    ∃ (A : Type) (_ : CommRing A) (_ : IsLocalRing A) (_ : Finite A) (_ : Algebra O A) (t : A)
      (a : ι → A), (∀ x ∈ Ideal.span {l} * IsLocalRing.maximalIdeal O, algebraMap O A x = 0) ∧
      t ^ (2 * (e + 1) * w + 2) = 0 ∧ algebraMap O A l * t ^ (2 * (e + 1) * w + 1) ≠ 0 ∧
      (∀ q ∈ K, a q = 0) ∧ (∀ q ∉ K, IsUnit (a q)) ∧
      MvPolynomial.aeval (fun q => a q * t) F ∣ t ^ ((e + 1) * w) := by
  classical
  obtain ⟨m, hmw, hmK, hmu⟩ := hF
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hl0 : l ≠ 0 := by
    rintro rfl
    simp at hl
  obtain ⟨e', u, hlu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hl0 hϖ
  have he' : e' = e := by
    have h1 := IsDiscreteValuationRing.addVal_def l u hϖ e' hlu
    rw [hl] at h1
    exact_mod_cast h1.symm
  rw [he'] at hlu
  have hmax : IsLocalRing.maximalIdeal O = Ideal.span {ϖ} := hϖ.maximalIdeal_eq
  obtain ⟨I, hI⟩ : ∃ I : Ideal O, I = Ideal.span {l} * IsLocalRing.maximalIdeal O := ⟨_, rfl⟩
  have hϖmem : ϖ ∈ IsLocalRing.maximalIdeal O :=
    (IsLocalRing.mem_maximalIdeal _).2 (mem_nonunits_iff.2 hϖ.not_isUnit)
  have hϖI : ϖ ^ (e + 1) ∈ I := by
    have h1 : ϖ ^ (e + 1) = ((↑u⁻¹ : O) * l) * ϖ := by
      rw [hlu, ← mul_assoc (↑u⁻¹ : O), Units.inv_mul, one_mul, pow_succ]
    rw [h1, hI]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton.2 (dvd_mul_left l _)) hϖmem
  have hpow : IsLocalRing.maximalIdeal O ^ (e + 1) ≤ I := by
    rw [hmax, Ideal.span_singleton_pow, Ideal.span_le, Set.singleton_subset_iff]
    exact hϖI
  have : Finite (O ⧸ IsLocalRing.maximalIdeal O) :=
    (inferInstance : Finite (IsLocalRing.ResidueField O))
  have : Finite (O ⧸ IsLocalRing.maximalIdeal O ^ (e + 1)) :=
    Ideal.finite_quotient_pow (IsNoetherian.noetherian _) _
  have : Finite (O ⧸ I) := Finite.of_surjective (Ideal.Quotient.factor hpow)
    (Ideal.Quotient.factor_surjective hpow)
  have hIm : I ≤ IsLocalRing.maximalIdeal O := by
    rw [hI]
    exact Ideal.mul_le_inf.trans inf_le_right
  have hIle : ∀ x ∈ I, IsLocalRing.residue O x = 0 := fun x hx =>
    (IsLocalRing.residue_eq_zero_iff x).2 (hIm hx)
  obtain ⟨φ, hφdef⟩ : ∃ φ : O ⧸ I →+* IsLocalRing.ResidueField O,
      ∀ x, φ (Ideal.Quotient.mk I x) = IsLocalRing.residue O x :=
    ⟨Ideal.Quotient.lift I (IsLocalRing.residue O) hIle, fun x => Ideal.Quotient.lift_mk I _ hIle⟩
  have hφsurj : Function.Surjective φ := by
    intro y
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
    exact ⟨Ideal.Quotient.mk I x, hφdef x⟩
  have hker : ∀ x : O ⧸ I, φ x = 0 → Ideal.Quotient.mk I ϖ ∣ x := by
    intro x hx
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [hφdef, IsLocalRing.residue_eq_zero_iff, hmax, Ideal.mem_span_singleton] at hx
    exact map_dvd _ hx
  obtain ⟨χ, hχdef⟩ : ∃ χ : O →+* AlgebraicClosure (IsLocalRing.ResidueField O),
      ∀ x, χ x = algebraMap _ _ (IsLocalRing.residue O x) :=
    ⟨(algebraMap _ _).comp (IsLocalRing.residue O), fun x => rfl⟩
  have hcoef : (F.map χ).coeff m ≠ 0 := by
    rw [MvPolynomial.coeff_map, hχdef]
    intro h0
    exact (hmu.map (IsLocalRing.residue O)).ne_zero
      ((map_eq_zero_iff _ (algebraMap _ _).injective).1 h0)
  obtain ⟨b, hbK, hbnK, hbcoef⟩ := exists_point K (F.map χ) m hmK hcoef
  obtain ⟨S, _, _, f, ψ, hfinj, hψf, hψker, hψsurj⟩ :=
    exists_lift φ hφsurj (Ideal.Quotient.mk I ϖ) hker b
  choose s hs using hψsurj
  have : Nontrivial S := ψ.domain_nontrivial
  obtain ⟨a, haK, hanK⟩ : ∃ a : ι → S, (∀ q ∈ K, a q = 0) ∧ (∀ q ∉ K, a q = s q) :=
    ⟨fun q => if q ∈ K then 0 else s q, fun q hq => if_pos hq, fun q hq => if_neg hq⟩
  have hψa : ∀ q, ψ (a q) = b q := by
    intro q
    by_cases hq : q ∈ K
    · rw [haK q hq, map_zero, hbK q hq]
    · rw [hanK q hq, hs]
  have hfπ : f (Ideal.Quotient.mk I ϖ) ^ (e + 1) = 0 := by
    rw [← map_pow, ← map_pow, Ideal.Quotient.eq_zero_iff_mem.2 hϖI, map_zero]
  have hnilS : ∀ x, ψ x = 0 → IsNilpotent x := by
    intro x hx
    obtain ⟨c, rfl⟩ := hψker x hx
    exact ⟨e + 1, by rw [mul_pow, hfπ, zero_mul]⟩
  have haU : ∀ q ∉ K, IsUnit (a q) := by
    intro q hq
    refine isUnit_of_map_ne_zero ψ hnilS ?_
    rw [hψa]
    exact hbnK q hq
  obtain ⟨hOS, hOSdef⟩ : ∃ h : O →+* S, ∀ x, h x = f (Ideal.Quotient.mk I x) :=
    ⟨f.comp (Ideal.Quotient.mk I), fun _ => rfl⟩
  obtain ⟨Pp, hPp⟩ : ∃ P : S[X], P = MvPolynomial.eval₂ (C.comp hOS) (fun q => C (a q) * X) F :=
    ⟨_, rfl⟩
  have hmapP : Pp.map ψ = MvPolynomial.aeval (fun q => C (b q) * X) (F.map χ) := by
    have e1 : (Polynomial.mapRingHom ψ).comp (C.comp hOS) = C.comp χ := by
      refine RingHom.ext fun x => ?_
      simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C, hOSdef, hψf,
        hφdef, hχdef]
    have e2 : (⇑(Polynomial.mapRingHom ψ) ∘ fun q => C (a q) * X) = fun q => C (b q) * X := by
      funext q
      simp [hψa]
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, Polynomial.algebraMap_eq, hPp,
      ← Polynomial.coe_mapRingHom, MvPolynomial.eval₂_comp_left, e1, e2]
  have hcoefP : ψ (Pp.coeff m.degree) ≠ 0 := by
    rw [← Polynomial.coeff_map, hmapP]
    exact hbcoef
  obtain ⟨hloc, hdiv⟩ := exists_truncation ψ (f (Ideal.Quotient.mk I ϖ)) (e + 1) w
    (2 * (e + 1) * w + 1) hfπ hψker Pp m.degree (by omega) hcoefP
  have hTmon : (X ^ (2 * (e + 1) * w + 1 + 1) : S[X]).Monic := Polynomial.monic_X_pow _
  have := finite_adjoinRoot_of_monic hTmon
  let alg : Algebra O (AdjoinRoot (X ^ (2 * (e + 1) * w + 1 + 1) : S[X])) :=
    ((AdjoinRoot.of _).comp hOS).toAlgebra
  refine ⟨AdjoinRoot (X ^ (2 * (e + 1) * w + 1 + 1) : S[X]), inferInstance, hloc, inferInstance, alg,
    AdjoinRoot.root _, fun q => AdjoinRoot.of _ (a q), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [RingHom.algebraMap_toAlgebra, RingHom.comp_apply, hOSdef, Ideal.Quotient.eq_zero_iff_mem.2 (hI ▸ hx), map_zero, map_zero]
  · rw [show 2 * (e + 1) * w + 2 = 2 * (e + 1) * w + 1 + 1 by ring, ← AdjoinRoot.mk_X, ← map_pow]
    exact AdjoinRoot.mk_self
  · intro h0
    rw [RingHom.algebraMap_toAlgebra, RingHom.comp_apply] at h0
    have h1 := adjoinRoot_eq_zero (r := hOS l) (j := 2 * (e + 1) * w + 1) hTmon
      (by rw [Polynomial.natDegree_X_pow]; omega) h0
    rw [hOSdef, ← map_zero f] at h1
    have hlI : l ∈ I := Ideal.Quotient.eq_zero_iff_mem.1 (hfinj h1)
    rw [hI, hmax, Ideal.span_singleton_mul_span_singleton, Ideal.mem_span_singleton] at hlI
    obtain ⟨c, hc⟩ := hlI
    apply hϖ.not_isUnit
    have h2 : l * 1 = l * (ϖ * c) := by
      rw [mul_one, ← mul_assoc]
      exact hc
    have h3 := mul_left_cancel₀ hl0 h2
    exact ⟨⟨ϖ, c, h3.symm, by rw [mul_comm]; exact h3.symm⟩, rfl⟩
  · intro q hq
    dsimp only
    rw [haK q hq, map_zero]
  · intro q hq
    exact (haU q hq).map _
  · have hev : MvPolynomial.aeval (fun q => AdjoinRoot.of (X ^ (2 * (e + 1) * w + 1 + 1) : S[X]) (a q) *
        AdjoinRoot.root _) F = AdjoinRoot.mk (X ^ (2 * (e + 1) * w + 1 + 1) : S[X]) Pp := by
      have e3 : (AdjoinRoot.mk (X ^ (2 * (e + 1) * w + 1 + 1) : S[X])).comp (C.comp hOS) =
          (AdjoinRoot.of _).comp hOS := by
        refine RingHom.ext fun x => ?_
        simp only [RingHom.comp_apply, AdjoinRoot.mk_C]
      have e4 : (⇑(AdjoinRoot.mk (X ^ (2 * (e + 1) * w + 1 + 1) : S[X])) ∘ fun q => C (a q) * X) =
          fun q => AdjoinRoot.of (X ^ (2 * (e + 1) * w + 1 + 1) : S[X]) (a q) * AdjoinRoot.root _ := by
        funext q
        simp [AdjoinRoot.mk_C, AdjoinRoot.mk_X]
      rw [MvPolynomial.aeval_def, RingHom.algebraMap_toAlgebra, hPp, MvPolynomial.eval₂_comp_left,
        e3, e4]
    rw [hev]
    exact hdiv
end GlobalTheory.NewPrime.LocalRing
