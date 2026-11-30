-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_NormalOpenMapping_proof_5a4396813ea2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T08:05:22.360507+00:00
-- url     : https://prove2.me/submissions/5a244f23-09cc-4a63-a2b0-caf14754c945

import Mathlib
import Definitions.hex_6e.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_Statements
import Definitions.hex_62.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StLinearNoetherNormalization
import Definitions.hex_21.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StNormalLocallyIrreducible
import Definitions.hex_89.hex_11.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StHolomorphicIsolatedFibreOpen
import Definitions.hex_48.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StNormalOpenMapping
import Definitions.hex_75.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PNormalOpenMapping
import Theorems.hex_84.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_normalOpenMapping_local_fin_e3b173e5219f

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.ComplexSets
open MvPolynomial Topology Metric Matrix
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.ComplexSets
namespace NormalOpenMapping
theorem _root_.solution
    (hNLI : NormalLocallyIrreducible.Statement)
    (hLNN : GroundTheory.Heights₂.Heights.ComplexSets.LinearNoetherNormalization.Statement)
    (hFB : GroundTheory.Heights₂.Heights.ComplexSets.FibreBound.Statement)
    (hDC : GroundTheory.Heights₂.Heights.ComplexSets.DiscriminantCover.Statement)
    (hIFO : HolomorphicIsolatedFibreOpen.Statement) :
    NormalOpenMapping.Statement := by
  intro σ _ I k U φ hI hic hdim hU hφ hinj hmaps
  classical

  set n := Fintype.card σ
  let e : σ ≃ Fin n := Fintype.equivFin σ
  let R : MvPolynomial σ ℂ ≃+* MvPolynomial (Fin n) ℂ := (MvPolynomial.renameEquiv ℂ e).toRingEquiv
  let I' : Ideal (MvPolynomial (Fin n) ℂ) := I.map (R : MvPolynomial σ ℂ →+* MvPolynomial (Fin n) ℂ)
  have hI' : I'.IsPrime := by
    have := hI
    exact Ideal.map_isPrime_of_equiv R
  let Q : (MvPolynomial σ ℂ ⧸ I) ≃+* (MvPolynomial (Fin n) ℂ ⧸ I') := Ideal.quotientEquiv I I' R rfl
  have hic' : IsIntegrallyClosed (MvPolynomial (Fin n) ℂ ⧸ I') := by
    have := hic
    exact IsIntegrallyClosed.of_equiv Q
  have hdim' : ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ I') = (k : ℕ) := by
    rw [← ringKrullDim_eq_of_ringEquiv Q, hdim]
  have hR : ∀ p : MvPolynomial σ ℂ, R p = rename e p := fun p => rfl
  have hmem : ∀ x : Fin n → ℂ, x ∈ zeroSetIn I' ↔ x ∘ e ∈ zeroSetIn I := by
    intro x
    constructor
    · intro hx q hq
      have h1 := hx (R q) (Ideal.mem_map_of_mem _ hq)
      rwa [hR, MvPolynomial.eval_rename] at h1
    · intro hx q hq
      obtain ⟨p, hp, rfl⟩ := (Ideal.mem_map_of_equiv R q).1 hq
      rw [hR, MvPolynomial.eval_rename]
      exact hx p hp

  set φ' : (Fin k → ℂ) → Fin n → ℂ := fun t j => φ t (e.symm j) with hφ'
  have hφ'e : ∀ t, φ' t ∘ e = φ t := fun t => by
    funext i
    simp [φ']
  have hφ'd : DifferentiableOn ℂ φ' U :=
    differentiableOn_pi.2 (fun j => (differentiableOn_pi.1 hφ) (e.symm j))
  have hinj' : Set.InjOn φ' U := by
    intro a ha b hb hab
    apply hinj ha hb
    rw [← hφ'e a, ← hφ'e b, hab]
  have hmaps' : Set.MapsTo φ' U (zeroSetIn I') := by
    intro t ht
    rw [hmem, hφ'e]
    exact hmaps ht
  have key : ∀ u ∈ U, ∃ B : Set (Fin n → ℂ), IsOpen B ∧ φ' u ∈ B ∧ zeroSetIn I' ∩ B ⊆ φ' '' U :=
    fun u hu => normalOpenMapping_local_fin hNLI hLNN hFB hDC hIFO I' U φ' hI' hic' hdim' hU hφ'd hinj'
      hmaps' u hu
  choose! Bf hBo hBm hBs using key

  let T : (σ → ℂ) → Fin n → ℂ := fun z j => z (e.symm j)
  have hTc : Continuous T := continuous_pi (fun j => continuous_apply (e.symm j))
  refine ⟨T ⁻¹' (⋃ u ∈ U, Bf u), (isOpen_biUnion (fun u hu => hBo u hu)).preimage hTc, ?_⟩
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨hmaps hu, Set.mem_iUnion₂.2 ⟨u, hu, hBm u hu⟩⟩
  · rintro ⟨hzX, hzO⟩
    obtain ⟨u, hu, hzu⟩ := Set.mem_iUnion₂.1 hzO
    have hTe : T z ∘ e = z := by
      funext i
      simp [T]
    have hz' : T z ∈ zeroSetIn I' := by
      rw [hmem, hTe]
      exact hzX
    obtain ⟨v, hv, hvz⟩ := hBs u hu ⟨hz', hzu⟩
    refine ⟨v, hv, ?_⟩
    rw [← hφ'e v, hvz, hTe]
end NormalOpenMapping
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.ComplexSets
