-- Prove2me | solution 2 for GlobalTheory.PlaceOrbit.exists_locId_host
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T09:00:43.094667+00:00
-- url     : https://prove2.me/submissions/2ab6f659-4d94-40f7-9b7b-5efc4a6c27aa

import Mathlib
import Definitions.hex_2a.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LamV
import Definitions.hex_26.hex_74.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCompletionEquiv
import Definitions.hex_bf.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FrobOrderSpec
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_51.hex_47.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_ICIntCp
import Definitions.hex_1a.hex_8b.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WittFractionToCpAlgebraMap
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_d4.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocIdOfCompletions
import Theorems.hex_50.hex_51.Thm_GlobalTheory_PlaceOrbit_exists_aut
import Theorems.hex_e9.hex_69.Thm_GlobalTheory_PlaceOrbit_p_mem_plc
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_PlaceOrbit_good_aut
import Theorems.hex_e6.hex_26.Thm_GlobalTheory_PlaceOrbit_fr_apply
import Theorems.hex_53.hex_7d.Thm_GlobalTheory_PlaceOrbit_degree_eq
import Theorems.hex_80.hex_76.Thm_GlobalTheory_PlaceOrbit_good_tw
import Theorems.hex_4a.hex_3d.Thm_GlobalTheory_PlaceOrbit_good_twF
import Theorems.hex_71.hex_63.Thm_GlobalTheory_PlaceOrbit_place_injective
import Theorems.hex_81.hex_7f.Thm_GlobalTheory_PlaceOrbit_place_surjective
import Theorems.hex_cc.hex_74.Thm_GlobalTheory_PlaceOrbit_exists_locId_of_completions
import Theorems.hex_fe.hex_e9.Thm_Formalism_BasicNotions_Host_conj_sqrtMinusD
import Theorems.hex_44.hex_56.Thm_Formalism_BasicNotions_Host_sqrtMinusD_sq
import Theorems.hex_54.hex_88.Thm_Formalism_BasicNotions_bridge_star_holds
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_f1.hex_a7.Thm_Formalism_FrobeniusOrbits_hostE_isGalois
import Theorems.hex_61.hex_7d.Thm_Formalism_HC_HostAx_hostE_isGalois
import Theorems.hex_55.hex_e3.Thm_Formalism_L2_Host_Frame_sqrtMinusD
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_65.hex_87.Thm_GlobalTheory_GO_PlWitt_exists_good
import Theorems.hex_07.hex_49.Thm_GlobalTheory_PlaceOrbit_exists_completion_equiv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsLocalRing Formalism.UG Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.L2.G GlobalTheory.GO.PlWitt
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.PlaceOrbit
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.PlaceOrbit
theorem _root_.solution {R : Ranks} {H : Host R} {p : ℕ} [hp : Fact p.Prime] {h : R.MA}
    (hun : ∀ Q : HeightOneSpectrum (𝓞 H.E), (p : 𝓞 H.E) ∈ Q.asIdeal → Algebra.IsUnramifiedAt ℤ Q.asIdeal)
    (hfr : ∀ Q : HeightOneSpectrum (𝓞 H.E), (p : 𝓞 H.E) ∈ Q.asIdeal → ∀ σ : H.E ≃ₐ[ℚ] H.E, IsArithFrobAt ℤ σ Q.asIdeal →
      σ = H.sigmaOf (c0, h))
    (h2 : 2 ≤ orderOf h) (he : Even (orderOf h)) {n : ℕ} (hn : n = orderOf h)
    {sp : Spaces R H.F H.E} {gp : Fin 2 → ℕ} {ι' : Type} [Fintype ι'] {hc : ι' → HCParam R} {C : ColumnChain R ι' hc}
    {A : ColumnsAtT R C} {clsLat : ∀ i, C.cls i → Submodule (𝓞 H.E) (sp.X i).V}
    (L : ColLevel R H.F H.E sp gp C A clsLat) (κ : QQ p n →+* ℂ_[p]) (lam : (algebraicClosure ℚ ℂ) →+* ℂ_[p]) :
    ∃ I : LocId L p (nOrb (zPsi R.toFrame h)) (WQ p n) (QQ p n),
      (∀ v x, κ (I.iw v x) = lamV lam (H.emb ((orbRep (zPsi R.toFrame h) v : R.Psi) : R.GG) x)) ∧
      ∀ v x, sig p n (I.iw v x) = I.iw v (H.sigmaOf ((c0, h) : R.GG) x) := by
  have := H.hostE_isGalois
  have hn0 : n ≠ 0 := by omega

  obtain ⟨Q₀, i₀, hi₀⟩ : ∃ (Q₀ : HeightOneSpectrum (𝓞 H.E)) (i₀ : H.E →+* Qn p n), Good Q₀ i₀ := by
    have : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
    obtain ⟨⟨P, hP, hPl⟩⟩ : Nonempty ((Ideal.span {(p : ℤ)}).primesOver (𝓞 H.E)) := inferInstance
    have hpP : (p : 𝓞 H.E) ∈ P := by
      have := Ideal.mem_span_singleton_self (p : ℤ)
      rwa [hPl.over, Ideal.mem_comap, map_natCast] at this
    let Q : HeightOneSpectrum (𝓞 H.E) := ⟨P, hP, fun e => by
      rw [e, Ideal.mem_bot] at hpP
      exact hp.out.ne_zero (Nat.cast_eq_zero.1 hpP)⟩
    have := hun Q hpP
    obtain ⟨m, j, hm, hj⟩ := exists_good Q hpP
    obtain rfl : m = n := (degree_eq hfr h2 he hj hm).trans hn.symm
    exact ⟨Q, j, hj⟩

  have hmem : ∀ x : H.E, H.φ₀ x ∈ algebraicClosure ℚ ℂ := fun x =>
    mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).algHom H.φ₀.toRatAlgHom)
  obtain ⟨γ, hγ⟩ := exists_aut (κ.comp i₀) (lam.comp (H.φ₀.codRestrict (algebraicClosure ℚ ℂ) hmem))
  let i : H.E →+* Qn p n := i₀.comp (γ : H.E →+* H.E)
  have hi : Good (plc i) i := good_aut hi₀ γ fun _ => rfl
  have hκ : ∀ x, κ (i x) = lamV lam (H.φ₀ x) := fun x => by
    rw [lamV, dif_pos (hmem x)]
    exact (hγ x).symm
  let rp : Fin (nOrb (zPsi R.toFrame h)) → R.GG := fun v => (orbRep (zPsi R.toFrame h) v : R.Psi)
  let pl : Fin (nOrb (zPsi R.toFrame h)) ≃ {v : HeightOneSpectrum (𝓞 H.F) // ((p : ℕ) : 𝓞 H.F) ∈ v.asIdeal} :=
    Equiv.ofBijective (fun v => ⟨plc (twF H i (rp v)), p_mem_plc _⟩)
      ⟨fun v v' e => place_injective hun hfr hi hn0 (congrArg Subtype.val e), fun w => by
        obtain ⟨v, hv⟩ := place_surjective hun hfr h2 he hi hn0 w.1 w.2
        exact ⟨v, Subtype.ext hv⟩⟩
  have hb0 : H.sqrtMinusD ≠ 0 := fun e => by
    have := H.sqrtMinusD_sq
    rw [e, zero_pow two_ne_zero, eq_comm, neg_eq_zero, Nat.cast_eq_zero] at this
    exact H.hyp.2.1.ne_zero this
  obtain ⟨I, -, hI⟩ := exists_locId_of_completions (W := WQ p n) L H.sqrtMinusD hb0
    ((bridge_star_holds R H _).trans H.conj_sqrtMinusD) pl (fun v => tw H i (rp v))
    fun v => exists_completion_equiv (good_twF hun hfr he hi hn0 (rp v))
  refine ⟨I, fun v x => ?_, fun v x => ?_⟩
  · rw [hI]
    exact hκ _
  · rw [hI, hI]
    exact fr_apply hfr (good_tw hi _) x
end GlobalTheory.PlaceOrbit
