-- Prove2me | solution 1 for GlobalTheory.FactorCertificate.descend
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:11:24.477604+00:00
-- url     : https://prove2.me/submissions/005189b0-ce1b-429d-b3c1-6a2786e1e5dd

import Mathlib
import Definitions.hex_fc.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MonicFactorCoeffNatDegreeLe
import Definitions.hex_b4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSubringNoMonicFactorisationSpecialisation
import Theorems.hex_cc.hex_d6.Thm_GlobalTheory_FactorCertificate_map_eqn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.FactorCertificate
namespace GlobalTheory.FactorCertificate
theorem _root_.solution {F : Type} [CommRing F] (Φ : F[X][X]) (a b m : ℕ)
    (h : (1 : MvPolynomial (Unk a b m) F) ∈ Ideal.span (Set.range (eqn Φ a b m))) :
    ∃ s : Finset F, ∀ R : Subring F, (s : Set F) ⊆ R → ∀ Ψ : R[X][X],
      Ψ.map (mapRingHom R.subtype) = Φ →
      (1 : MvPolynomial (Unk a b m) R) ∈ Ideal.span (Set.range (eqn Ψ a b m)) := by
  classical
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 h
  refine ⟨c.support.biUnion fun e => (c e).coeffs, fun R hR Ψ hΨ => ?_⟩
  have hl : ∀ e, ∃ q : MvPolynomial (Unk a b m) R,
      e ∈ c.support → MvPolynomial.map R.subtype q = c e := by
    intro e
    by_cases he : e ∈ c.support
    · have : c e ∈ Set.range (MvPolynomial.map (σ := Unk a b m) R.subtype) := by
        rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
        intro y hy
        exact ⟨⟨y, hR (by
          simp only [Finset.coe_biUnion, Set.mem_iUnion]
          exact ⟨e, he, hy⟩)⟩, rfl⟩
      obtain ⟨q, hq⟩ := this
      exact ⟨q, fun _ => hq⟩
    · exact ⟨0, fun h => absurd h he⟩
  choose q hq using hl
  have h1 : ∑ e ∈ c.support, q e * eqn Ψ a b m e = 1 := by
    apply MvPolynomial.map_injective R.subtype Subtype.val_injective
    rw [map_sum, map_one, ← hc, Finsupp.sum]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [map_mul, hq e he, map_eqn, hΨ, smul_eq_mul]
  rw [← h1]
  exact Ideal.sum_mem _ fun e _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨e, rfl⟩)
end GlobalTheory.FactorCertificate
