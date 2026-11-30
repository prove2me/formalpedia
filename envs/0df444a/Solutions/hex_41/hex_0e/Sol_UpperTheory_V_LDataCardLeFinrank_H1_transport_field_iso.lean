-- Prove2me | solution 1 for UpperTheory.V.LDataCardLeFinrank.H1_transport_field_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:58:11.165141+00:00
-- url     : https://prove2.me/submissions/0b24a99e-bb26-443a-98e2-fbcf8fa0ba7a

import Mathlib
import Definitions.hex_8e.hex_95.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LengthEqAddEigen
import Definitions.hex_8e.hex_59.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_ShaLenEqShaInv
import Definitions.hex_a1.hex_b4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_GsTransport
import Definitions.hex_bd.hex_67.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_MemShaIffResMemAbsoluteSha
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ef.hex_47.Thm_GlobalTheory_CycInertial_coe_gen
import Theorems.hex_ac.hex_bf.Thm_KStar_Schema_IsCost_map
import Theorems.hex_53.hex_a7.Thm_KStar_TotallyRealRoots_cyclotomicCharacter_conj
import Theorems.hex_d0.hex_1b.Thm_ReciprocityTheory_Gal_continuous_toGS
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
import Theorems.hex_e8.hex_33.Thm_UpperTheory_V_LDataCardLeFinrank_gsTransport
import Theorems.hex_c3.hex_da.Thm_UpperTheory_V_LDataCardLeFinrank_injective_infl
import Theorems.hex_4b.hex_63.Thm_UpperTheory_V_LDataCardLeFinrank_map_Sha
import Theorems.hex_d0.hex_30.Thm_UpperTheory_V_LDataCardLeFinrank_mk_mem_ShaAbs
import Theorems.hex_18.hex_55.Thm_UpperTheory_V_LDataCardLeFinrank_placeTransport
import Theorems.hex_a2.hex_e9.Thm_UpperTheory_V_conjGS_toGS
import Theorems.hex_64.hex_92.Thm_UpperTheory_V_conjGal_apply
import Theorems.hex_49.hex_b0.Thm_UpperTheory_V_exists_cocycle_h1TwistConjByLift_mk_eq_mk
import Theorems.hex_01.hex_97.Thm_UpperTheory_V_galois_action_cohomology_eq_conj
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
attribute [local simp] GlobalTheory.CycInertial.coe_gen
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
open NumberField IsDedekindDomain ReciprocityTheory.Gal Formalism.ConjugateSelfDual Formalism.GaloisCohomology UpperTheory.V.LDataCardLeFinrank
section
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
  {F' Ω' : Type} [Field F'] [NumberField F'] [Field Ω'] [Algebra F' Ω'] [IsAlgClosure F' Ω']
  {l : ℕ} [Fact l.Prime]
private theorem mem_sha_iff_res_mem_absolute_sha (D : LData F Ω l) (e : ℤ) (x : H1 (qzTw D e)) :
    x ∈ Sha D e ↔ resH1 (qzTw D e) (toGS Ω _) (continuous_toGS Ω _) x ∈
      ShaAbs ((qzTw D e).comp (toGS Ω _)) (Above F l) := by
  constructor
  · intro hx
    rw [← map_Sha D e]
    exact Submodule.mem_map_of_mem hx
  · intro hx
    rw [← map_Sha D e] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    rwa [← injective_infl D e hyx]
private theorem pairH1DecompositionMap_qzTw_mem_sha (D : LData F Ω l) (D' : LData F' Ω' l) (e : ℤ) (f : F →+* F') (σ : Ω ≃+* Ω')
    (hσ : ∀ x, σ (algebraMap F Ω x) = algebraMap F' Ω' (f x)) (φ : G F' Ω' →* G F Ω)
    (hφ : ∀ g x, σ (φ g x) = g (σ x))
    (ψ : GS Ω' (D'.S : Set (HeightOneSpectrum (𝓞 F'))) →* GS Ω (D.S : Set (HeightOneSpectrum (𝓞 F))))
    (hψ : Continuous ψ) (hc : ∀ g, ψ (toGS Ω' _ g) = toGS Ω _ (φ g))
    (hq : ∀ g m, (LinearMap.id : QZ l →ₗ[ℤ_[l]] QZ l) (qzTw D e (ψ g) m) = qzTw D' e g (LinearMap.id (R := ℤ_[l]) m))
    (x : H1 (qzTw D e)) (hx : x ∈ Sha D e) :
    pairH1DecompositionMap (qzTw D e) (qzTw D' e) ψ hψ LinearMap.id continuous_id hq x ∈ Sha D' e := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [mem_sha_iff_res_mem_absolute_sha] at hx ⊢
  simp only [resH1, pairH1DecompositionMap, Submodule.mapQ_apply] at hx ⊢
  rw [mk_mem_ShaAbs] at hx ⊢
  obtain ⟨hxa, hxb⟩ := hx
  constructor
  · intro v' hv' A' hA'
    obtain ⟨v, A, hA, hab, -, hdec, hine⟩ := placeTransport F Ω F' Ω' f σ hσ φ hφ v' A' hA'
    obtain ⟨m, hm⟩ := hxa v ((hab l).2 hv') A hA
    refine ⟨m, fun g hg => ?_⟩
    have h1 := hm (φ g) ((hdec g).2 hg)
    have h2 := hq (toGS Ω' (↑D'.S : Set (HeightOneSpectrum (𝓞 F'))) g) m
    simp only [LinearMap.id_apply] at h2
    change (z : GS Ω (↑D.S : Set (HeightOneSpectrum (𝓞 F))) → QZ l) (toGS Ω (↑D.S : Set (HeightOneSpectrum (𝓞 F))) (φ g)) = qzTw D e (toGS Ω (↑D.S : Set (HeightOneSpectrum (𝓞 F))) (φ g)) m - m at h1
    change LinearMap.id ((z : GS Ω (↑D.S : Set (HeightOneSpectrum (𝓞 F))) → QZ l) (ψ (toGS Ω' (↑D'.S : Set (HeightOneSpectrum (𝓞 F'))) g))) = qzTw D' e (toGS Ω' (↑D'.S : Set (HeightOneSpectrum (𝓞 F'))) g) m - m
    rw [LinearMap.id_apply, hc, h1, ← hc, h2]
  · intro v' hv' A' hA'
    obtain ⟨v, A, hA, hab, -, hdec, hine⟩ := placeTransport F Ω F' Ω' f σ hσ φ hφ v' A' hA'
    obtain ⟨m, hm⟩ := hxb v (fun h => hv' ((hab l).1 h)) A hA
    refine ⟨m, fun g hg => ?_⟩
    have h1 := hm (φ g) ((hine g).2 hg)
    have h2 := hq (toGS Ω' (↑D'.S : Set (HeightOneSpectrum (𝓞 F'))) g) m
    simp only [LinearMap.id_apply] at h2
    change (z : GS Ω (↑D.S : Set (HeightOneSpectrum (𝓞 F))) → QZ l) (toGS Ω (↑D.S : Set (HeightOneSpectrum (𝓞 F))) (φ g)) = qzTw D e (toGS Ω (↑D.S : Set (HeightOneSpectrum (𝓞 F))) (φ g)) m - m at h1
    change LinearMap.id ((z : GS Ω (↑D.S : Set (HeightOneSpectrum (𝓞 F))) → QZ l) (ψ (toGS Ω' (↑D'.S : Set (HeightOneSpectrum (𝓞 F'))) g))) = qzTw D' e (toGS Ω' (↑D'.S : Set (HeightOneSpectrum (𝓞 F'))) g) m - m
    rw [LinearMap.id_apply, hc, h1, ← hc, h2]
end
end

set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.Gal Formalism.ConjugateSelfDual Formalism.GaloisCohomology UpperTheory.V.LDataCardLeFinrank
namespace UpperTheory.V.LDataCardLeFinrank
theorem _root_.solution :
    ∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (F' Ω' : Type) [Field F'] [NumberField F'] [Field Ω'] [Algebra F' Ω'] [IsAlgClosure F' Ω'] (l : ℕ) [Fact l.Prime] (D : LData F Ω l) (D' : LData F' Ω' l) (f : F ≃+* F') (e : ℤ), ∃ Φ : H1 (qzTw D e) ≃ₗ[ℤ_[l]] H1 (qzTw D' e),
      (Sha D e).map Φ.toLinearMap = Sha D' e ∧ ∀ (τ : F ≃+* F) (τ' : F' ≃+* F'), (∀ x, f (τ x) = τ' (f x)) → ∀ x, Φ (UpperTheory.V.galoisActionOnCohomology D e τ x) = UpperTheory.V.galoisActionOnCohomology D' e τ' (Φ x) := by
  intro F Ω _ _ _ _ _ F' Ω' _ _ _ _ _ l _ D D' f e
  haveI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed F
  haveI : IsAlgClosed Ω' := IsAlgClosure.isAlgClosed F'
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap F Ω).injective
  haveI : CharZero Ω' := charZero_of_injective_algebraMap (algebraMap F' Ω').injective
  let σ : Ω ≃+* Ω' := IsAlgClosure.equivOfEquiv Ω Ω' f
  have hσ : ∀ x, σ (algebraMap F Ω x) = algebraMap F' Ω' (f x) :=
    fun x => IsAlgClosure.equivOfEquiv_algebraMap Ω Ω' f x
  obtain ⟨φ, ψ, -, -, hψ, hψs, hφ, hc, hchi⟩ := gsTransport F Ω F' Ω' l D D' f σ hσ
  have hq : ∀ g m, (LinearMap.id : QZ l →ₗ[ℤ_[l]] QZ l) (qzTw D e ((ψ : GS Ω' (D'.S : Set (HeightOneSpectrum (𝓞 F'))) →* GS Ω (D.S : Set (HeightOneSpectrum (𝓞 F)))) g) m) = qzTw D' e g (LinearMap.id (R := ℤ_[l]) m) := by
    intro g m
    simp only [LinearMap.id_apply, UpperTheory.V.qzTw_apply, MonoidHom.coe_coe, hchi]
  have hq' : ∀ g m, (LinearMap.id : QZ l →ₗ[ℤ_[l]] QZ l) (qzTw D' e ((ψ.symm : GS Ω (D.S : Set (HeightOneSpectrum (𝓞 F))) →* GS Ω' (D'.S : Set (HeightOneSpectrum (𝓞 F')))) g) m) = qzTw D e g (LinearMap.id (R := ℤ_[l]) m) := by
    intro g m
    simp only [LinearMap.id_apply, UpperTheory.V.qzTw_apply, MonoidHom.coe_coe, ← hchi, MulEquiv.apply_symm_apply]
  let Φ := pairH1DecompositionMap (qzTw D e) (qzTw D' e) (ψ : GS Ω' (D'.S : Set (HeightOneSpectrum (𝓞 F'))) →* GS Ω (D.S : Set (HeightOneSpectrum (𝓞 F)))) hψ LinearMap.id continuous_id hq
  let Ψ := pairH1DecompositionMap (qzTw D' e) (qzTw D e) (ψ.symm : GS Ω (D.S : Set (HeightOneSpectrum (𝓞 F))) →* GS Ω' (D'.S : Set (HeightOneSpectrum (𝓞 F')))) hψs LinearMap.id continuous_id hq'
  have hΦΨ : Φ.comp Ψ = LinearMap.id := by
    apply Submodule.linearMap_qext
    ext z g
    simp [Φ, Ψ, pairH1DecompositionMap, compatiblePairCocycles1]
  have hΨΦ : Ψ.comp Φ = LinearMap.id := by
    apply Submodule.linearMap_qext
    ext z g
    simp [Φ, Ψ, pairH1DecompositionMap, compatiblePairCocycles1]
  have hσ' : ∀ x, σ.symm (algebraMap F' Ω' x) = algebraMap F Ω (f.symm x) := by
    intro x
    rw [RingEquiv.symm_apply_eq, hσ, RingEquiv.apply_symm_apply]
  have hφ' : ∀ g x, σ.symm (φ.symm g x) = g (σ.symm x) := by
    intro g x
    have h := hφ (φ.symm g) (σ.symm x)
    rw [MulEquiv.apply_symm_apply, RingEquiv.apply_symm_apply] at h
    rw [← h, RingEquiv.symm_apply_apply]
  have hc' : ∀ g, ψ.symm (toGS Ω (↑D.S : Set (HeightOneSpectrum (𝓞 F))) g) = toGS Ω' (↑D'.S : Set (HeightOneSpectrum (𝓞 F'))) (φ.symm g) := by
    intro g
    rw [MulEquiv.symm_apply_eq, hc, MulEquiv.apply_symm_apply]
  refine ⟨LinearEquiv.ofLinear Φ Ψ hΦΨ hΨΦ, ?_, ?_⟩
  · apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact pairH1DecompositionMap_qzTw_mem_sha D D' e f.toRingHom σ hσ φ.toMonoidHom hφ _ hψ (fun g => hc g) hq x hx
    · intro y hy
      refine ⟨Ψ y, ?_, ?_⟩
      · exact pairH1DecompositionMap_qzTw_mem_sha D' D e f.symm.toRingHom σ.symm hσ' φ.symm.toMonoidHom hφ' _ hψs (fun g => hc' g) hq' y hy
      · exact LinearMap.congr_fun hΦΨ y
  · intro τ τ' hτ x
    obtain ⟨σ1, h1⟩ := UpperTheory.V.exists_isLift (Ω := Ω) τ
    let σ1' : Ω' ≃+* Ω' := σ.symm.trans (σ1.trans σ)
    have h1' : UpperTheory.V.IsLift τ' σ1' := by
      intro y
      obtain ⟨y0, rfl⟩ := f.surjective y
      show σ (σ1 (σ.symm (algebraMap F' Ω' (f y0)))) = algebraMap F' Ω' (τ' (f y0))
      rw [← hσ, RingEquiv.symm_apply_apply, h1, hσ, hτ]
    rw [UpperTheory.V.galois_action_cohomology_eq_conj D e h1, UpperTheory.V.galois_action_cohomology_eq_conj D' e h1']
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨z1, hz1, hz1v⟩ := UpperTheory.V.exists_cocycle_h1TwistConjByLift_mk_eq_mk D e h1 z
    simp only [LinearEquiv.ofLinear_apply]
    rw [hz1]
    have hΦmk : ∀ w, Φ (Submodule.Quotient.mk w) = Submodule.Quotient.mk (compatiblePairCocycles1 (qzTw D e) (qzTw D' e) _ hψ LinearMap.id continuous_id hq w) := fun w => rfl
    rw [hΦmk, hΦmk]
    obtain ⟨z2, hz2, hz2v⟩ := UpperTheory.V.exists_cocycle_h1TwistConjByLift_mk_eq_mk D' e h1' (compatiblePairCocycles1 (qzTw D e) (qzTw D' e) _ hψ LinearMap.id continuous_id hq z)
    rw [hz2]
    congr 1
    apply Subtype.ext
    funext g'
    rw [hz2v]
    show LinearMap.id ((z1 : GS Ω (↑D.S : Set (HeightOneSpectrum (𝓞 F))) → QZ l) (ψ g')) = UpperTheory.V.twScal l σ1' e • LinearMap.id ((z : GS Ω (↑D.S : Set (HeightOneSpectrum (𝓞 F))) → QZ l) (ψ (UpperTheory.V.conjGS D' h1' g')))
    rw [LinearMap.id_apply, LinearMap.id_apply, hz1v]
    have htw : UpperTheory.V.twScal l σ1' e = UpperTheory.V.twScal l σ1 e := by
      unfold UpperTheory.V.twScal
      rw [KStar.TotallyRealRoots.cyclotomicCharacter_conj (l := l) σ σ1 σ1' (fun x => by simp [σ1'])]
    have hsurj : Function.Surjective (toGS Ω' (↑D'.S : Set (HeightOneSpectrum (𝓞 F')))) := QuotientGroup.mk'_surjective _
    have hconj : UpperTheory.V.conjGS D h1 (ψ g') = ψ (UpperTheory.V.conjGS D' h1' g') := by
      obtain ⟨g0, rfl⟩ := hsurj g'
      rw [hc, UpperTheory.V.conjGS_toGS, UpperTheory.V.conjGS_toGS, hc]
      congr 1
      have key : ∀ y, φ g0 y = σ.symm (g0 (σ y)) := fun y => by rw [RingEquiv.eq_symm_apply, hφ]
      ext x
      apply σ.injective
      rw [hφ, UpperTheory.V.conjGal_apply, UpperTheory.V.conjGal_apply, key]
      simp [σ1']
    rw [htw, hconj]
end UpperTheory.V.LDataCardLeFinrank
