-- Prove2me | solution 1 for GlobalTheory.mem_of_forall_annihilator_annihilator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:55:29.951146+00:00
-- url     : https://prove2.me/submissions/7c046ffd-1aa3-4719-b272-e2f2fb2d025d

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_21.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoefficientRingIntegersCompactAdicPropertiesStatement
import Definitions.hex_c1.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemOfForallAnnihilatorAnnihilatorFieldModInteger
import Theorems.hex_b4.hex_8c.Thm_GlobalTheory_DoubleAnnihilator_mk_eq_zero_iff
import Theorems.hex_90.hex_19.Thm_GlobalTheory_DoubleAnnihilator_baer
import Theorems.hex_59.hex_1d.Thm_GlobalTheory_DoubleAnnihilator_endo_on_torsion
import Theorems.hex_8b.hex_09.Thm_GlobalTheory_DoubleAnnihilator_exists_pow_mul_mem
import Theorems.hex_c6.hex_74.Thm_GlobalTheory_DoubleAnnihilator_not_isUnit_of_adicComplete
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e7.hex_24.Thm_GlobalTheory_T_coefficient_ring_integers_compact_adic_properties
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
import Theorems.hex_c4.hex_e9.Thm_Reformulated_AutPerF_Bst_mk_eq_zero_iff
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



set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
open GlobalTheory
open GlobalTheory.DoubleAnnihilator
namespace GlobalTheory
theorem _root_.solution :
    ∀ (l : ℕ) [Fact l.Prime] (LL : Type) [Field LL] [Algebra ℚ_[l] LL] [TopologicalSpace LL]
      (O : Type) [CommRing O] [Algebra O LL], GoodO (Qp := ℚ_[l]) LL O →
      ∀ (M N : Type) [AddCommGroup M] [Module O M] [AddCommGroup N] [Module O N] [Module.Finite O M]
        (β : M →ₗ[O] N →ₗ[O] (LL ⧸ LinearMap.range (Algebra.linearMap O LL))) (S : Submodule O N),
        (∀ c, (∀ d, β d c = 0) → c ∈ S) →
          ∀ c, (∀ d, (∀ s ∈ S, β d s = 0) → β d c = 0) → c ∈ S := by
  intro l _ LL _ _ _ O _ _ hO M N _ _ _ _ _ β S hker c hc
  classical
  obtain ⟨-, hRc, -, hAd⟩ := GlobalTheory.T.coefficient_ring_integers_compact_adic_properties l LL O hO
  obtain ⟨⟨hD, hDVR, hFr⟩, -, -, hTR, hOpen⟩ := hO
  haveI := hD; haveI := hDVR; haveI := hFr; haveI := hTR
  have hinj : Function.Injective (algebraMap O LL) := IsFractionRing.injective O LL
  set ℓ : O := ((l : ℕ) : O) with hℓ_def
  have hℓLL : algebraMap O LL ℓ ≠ 0 := by
    rw [hℓ_def, map_natCast]
    intro h
    have h' : algebraMap ℚ_[l] LL (l : ℚ_[l]) = 0 := by rw [map_natCast]; exact h
    rw [map_eq_zero_iff _ (algebraMap ℚ_[l] LL).injective] at h'
    exact (Fact.out : l.Prime).ne_zero (by exact_mod_cast h')
  have hℓ0 : ℓ ≠ 0 := fun h => hℓLL (by rw [h, map_zero])
  have hℓu : ¬ IsUnit ℓ := not_isUnit_of_adicComplete ℓ hAd
  set R : Set LL := Set.range (algebraMap O LL) with hR_def
  have hRcl : IsClosed R := by
    have h1 := AddSubgroup.isClosed_of_isOpen ((algebraMap O LL).toAddMonoidHom.range)
      (by simpa using hOpen)
    simpa using h1
  obtain ⟨r, v, hv⟩ := Module.Finite.exists_fin (R := O) (M := M)
  have hspan : ∀ d : M, ∃ a : Fin r → O, ∑ i, a i • v i = d := fun d =>
    (Submodule.mem_span_range_iff_exists_fun O).mp (hv ▸ Submodule.mem_top)
  have hlift : ∀ (s : N) (i : Fin r), ∃ z : LL,
      (Submodule.Quotient.mk z : LL ⧸ LinearMap.range (Algebra.linearMap O LL)) = β (v i) s :=
    fun s i => Submodule.Quotient.mk_surjective _ _
  choose y hy using hlift
  have hexp : ∀ (a : Fin r → O) (s : N), β (∑ i, a i • v i) s =
      Submodule.Quotient.mk (∑ i, algebraMap O LL (a i) * y s i) := by
    intro a s
    rw [← Submodule.mkQ_apply, map_sum, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, LinearMap.smul_apply, ← hy, Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul,
      Algebra.smul_def]

  let L : N → (Fin r → LL) → LL := fun s x => ∑ i, x i * y s i
  have hLc : ∀ s, Continuous (L s) := fun s => by
    simp only [L]; fun_prop
  let K : Set (Fin r → LL) := Set.univ.pi (fun _ => R)
  have hKc : IsCompact K := isCompact_univ_pi (fun _ => hRc)
  let U : Set (Fin r → LL) := {x | L c x ∈ R}
  have hUo : IsOpen U := hOpen.preimage (hLc c)
  let T : S → Set (Fin r → LL) := fun s => {x | L s.1 x ∈ R}
  have hTcl : ∀ s, IsClosed (T s) := fun s => hRcl.preimage (hLc s.1)
  have hempty : (K \ U) ∩ ⋂ s, T s = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_diff, Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨hK, hU⟩, hT⟩
    have hK' : ∀ i, ∃ a : O, algebraMap O LL a = x i := fun i => hK i (Set.mem_univ i)
    choose a ha using hK'
    have hx : x = fun i => algebraMap O LL (a i) := funext fun i => (ha i).symm
    subst hx
    apply hU
    have h1 := hc (∑ i, a i • v i) (fun s hs => by
      rw [hexp, mk_eq_zero_iff]; exact hT ⟨s, hs⟩)
    rw [hexp, mk_eq_zero_iff] at h1
    exact h1
  obtain ⟨F, hF⟩ := (hKc.diff hUo).elim_finite_subfamily_closed T hTcl hempty
  have hfin : ∀ d : M, (∀ s ∈ F, β d s.1 = 0) → β d c = 0 := by
    intro d hd
    obtain ⟨a, rfl⟩ := hspan d
    by_contra hne
    have hx : (fun i => algebraMap O LL (a i)) ∈ (K \ U) ∩ ⋂ s ∈ F, T s := by
      refine ⟨⟨fun i _ => ⟨a i, rfl⟩, fun hU => hne ?_⟩, ?_⟩
      · rw [hexp, mk_eq_zero_iff]; exact hU
      · simp only [Set.mem_iInter]
        intro s hs
        have h2 := hd s hs
        rw [hexp, mk_eq_zero_iff] at h2
        exact h2
    rw [hF] at hx
    exact hx

  let τ : M →ₗ[O] (F → LL ⧸ LinearMap.range (Algebra.linearMap O LL)) :=
    LinearMap.pi (fun s : F => β.flip s.1.1)
  have hτ : ∀ d (s : F), τ d s = β d s.1.1 := fun d s => rfl
  have hker' : LinearMap.ker τ ≤ LinearMap.ker (β.flip c) := by
    intro d hd
    rw [LinearMap.mem_ker] at hd ⊢
    rw [LinearMap.flip_apply]
    apply hfin d
    intro s hs
    have h3 := congr_fun hd ⟨s, hs⟩
    rw [hτ] at h3
    exact h3
  obtain ⟨G, hG⟩ := (baer hinj).extension_property ((LinearMap.ker τ).liftQ τ le_rfl)
    (LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl))
    ((LinearMap.ker τ).liftQ (β.flip c) hker')
  have hφG : ∀ d, β d c = G (τ d) := fun d => by
    have h4 := LinearMap.congr_fun hG (Submodule.Quotient.mk d)
    simp only [LinearMap.comp_apply, Submodule.liftQ_apply, LinearMap.flip_apply] at h4
    exact h4.symm

  have htor : ∀ s : N, ∃ n : ℕ, ∀ d : M, ℓ ^ n • β d s = 0 := by
    intro s
    have h5 : ∀ i : Fin r, ∃ k : ℕ, ∀ m, k ≤ m → ℓ ^ m • β (v i) s = 0 := by
      intro i
      obtain ⟨k, b, hb⟩ := exists_pow_mul_mem ℓ hℓ0 hℓu (y s i)
      refine ⟨k, fun m hm => ?_⟩
      rw [← hy, ← Submodule.Quotient.mk_smul, mk_eq_zero_iff]
      refine ⟨ℓ ^ (m - k) * b, ?_⟩
      rw [map_mul, hb, Algebra.smul_def, map_pow, map_pow, ← mul_assoc, ← pow_add,
        Nat.sub_add_cancel hm]
    choose k hk using h5
    refine ⟨Finset.univ.sup k, fun d => ?_⟩
    obtain ⟨a, rfl⟩ := hspan d
    rw [map_sum, LinearMap.sum_apply, Finset.smul_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul, LinearMap.smul_apply, smul_comm, hk i _ (Finset.le_sup (Finset.mem_univ i)),
      smul_zero]
  choose n hn using htor
  have hcoef : ∀ s : F, ∃ cs : O, ∀ e : LL ⧸ LinearMap.range (Algebra.linearMap O LL),
      ℓ ^ (n s.1.1) • e = 0 → G (Pi.single s e) = cs • e := fun s => by
    obtain ⟨cs, hcs⟩ := endo_on_torsion ℓ hℓLL
      (G ∘ₗ LinearMap.single O (fun _ : F => LL ⧸ LinearMap.range (Algebra.linearMap O LL)) s)
      (n s.1.1)
    exact ⟨cs, fun e he => by simpa using hcs e he⟩
  choose cs hcs using hcoef
  have hkey : ∀ d, β d c = β d (∑ s : F, cs s • s.1.1) := by
    intro d
    rw [hφG d, ← Finset.univ_sum_single (τ d), map_sum, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hτ, hcs s _ (hn _ d), map_smul]
  have hdiff : c - ∑ s : F, cs s • s.1.1 ∈ S :=
    hker _ (fun d => by rw [map_sub, sub_eq_zero]; exact hkey d)
  have hsum : ∑ s : F, cs s • s.1.1 ∈ S := Submodule.sum_mem _ fun s _ => S.smul_mem _ s.1.2
  simpa using S.add_mem hdiff hsum
end GlobalTheory
