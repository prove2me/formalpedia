-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_DerivationMinorOfDetection_proof_458b3216319a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T04:57:27.108031+00:00
-- url     : https://prove2.me/submissions/0d05422a-6dfa-43f1-8742-222c5ecd74ae

import Mathlib
import Definitions.hex_6e.hex_3a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StDerivationMinorOfDetection
import Definitions.hex_f2.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PDerivationMinorOfDetection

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
open IsLocalRing
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.ComplexSets
namespace DerivationMinorOfDetection
theorem _root_.solution : DerivationMinorOfDetection.Statement := by
  intro T _ P _ h f hfP hind hdet
  let A := Localization.AtPrime P
  let K := ResidueField A
  let π : T →+* K := (residue A).comp (algebraMap T A)
  have hπ : ∀ x, π x = 0 ↔ x ∈ P := fun x => by
    show residue A (algebraMap T A x) = 0 ↔ x ∈ P
    rw [residue_eq_zero_iff]
    exact IsLocalization.AtPrime.to_map_mem_maximal_iff A P x
  let v : Derivation ℤ T T → Fin h → K := fun D i => π (D (f i))
  have hspan : Submodule.span K (Set.range v) = ⊤ := by
    by_contra hne
    obtain ⟨φ, hφ0, hφ⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    have hφv : ∀ w : Fin h → K, φ w = ∑ i, w i * φ (Pi.single i 1) := fun w => by
      conv_lhs => rw [pi_eq_sum_univ w]
      simp only [map_sum, map_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 2
      funext j
      simp [Pi.single_apply, eq_comm]
    choose a ha using fun i => residue_surjective (R := A) (φ (Pi.single i 1))
    obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples P.primeCompl Finset.univ a
    choose b hb using fun i => hs i (Finset.mem_univ i)
    have hπb : ∀ i, π (b i) = π s * φ (Pi.single i 1) := fun i => by
      simp only [π, RingHom.comp_apply, hb i, Algebra.smul_def, map_mul, ha]
    have hsq := hdet (∑ i, b i * f i) (Ideal.sum_mem _ fun i _ => P.mul_mem_left _ (hfP i)) fun D => by
      have h1 : ∑ i, b i * D (f i) ∈ P := by
        have hD : φ (v D) = 0 := hφ (Submodule.subset_span ⟨D, rfl⟩)
        rw [hφv] at hD
        rw [← hπ, map_sum]
        simp only [map_mul, hπb]
        rw [show ∑ i, π s * φ (Pi.single i 1) * π (D (f i)) = π s * ∑ i, v D i * φ (Pi.single i 1) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by simp only [v]; ring, hD, mul_zero]
      have hl : ∀ i, D (b i * f i) = b i * D (f i) + f i * D (b i) := fun i => by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      rw [map_sum]
      simp only [hl, Finset.sum_add_distrib]
      exact P.add_mem h1 (Ideal.sum_mem _ fun i _ => P.mul_mem_right _ (hfP i))
    have hbP : ∀ i, b i ∈ P := fun i => (IsLocalization.AtPrime.to_map_mem_maximal_iff A P _).1
      (hind (fun i => algebraMap T A (b i)) (by simpa only [map_sum, map_mul] using hsq) i)
    have hsP : π s ≠ 0 := fun h0 => s.2 ((hπ s).1 h0)
    have he : ∀ i, φ (Pi.single i 1) = 0 := fun i => by
      have := (hπ (b i)).2 (hbP i)
      rw [hπb] at this
      exact (mul_eq_zero.1 this).resolve_left hsP
    exact hφ0 (LinearMap.ext fun w => by simp [hφv w, he])
  obtain ⟨κ, a, -, hsp, hli⟩ := exists_linearIndependent'.{0} K v
  let bas := Module.Basis.mk hli (by rw [hsp, hspan])
  have hfin : Finite κ := Module.Finite.finite_basis bas
  have hκ : Nat.card κ = h := by rw [← Module.finrank_eq_nat_card_basis bas, Module.finrank_fin_fun]
  let e : Fin h ≃ κ := (finCongr hκ.symm).trans (Finite.equivFin κ).symm
  refine ⟨fun j => a (e j), fun hmem => ?_⟩
  have hunit : IsUnit (Matrix.of fun i j => v (a (e j)) i) := by
    rw [← Matrix.linearIndependent_cols_iff_isUnit]
    exact hli.comp e e.injective
  have hne : π (Matrix.of fun i j => a (e j) (f i)).det ≠ 0 := by
    rw [RingHom.map_det]
    exact ((Matrix.isUnit_iff_isUnit_det _).1 hunit).ne_zero
  exact hne ((hπ _).2 hmem)
end DerivationMinorOfDetection
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.ComplexSets
