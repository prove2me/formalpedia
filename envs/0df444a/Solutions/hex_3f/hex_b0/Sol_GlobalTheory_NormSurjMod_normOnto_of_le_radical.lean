-- Prove2me | solution 1 for GlobalTheory.NormSurjMod.normOnto_of_le_radical
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:21:40.137308+00:00
-- url     : https://prove2.me/submissions/46cb51b7-aca7-4501-87a2-6f320f1b8095

import Mathlib
import Definitions.hex_4d.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulInvolEqOfFixed
import Definitions.hex_4f.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormOntoOfLeRadical

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.NormSurjMod
variable {R : Type} [CommRing R]
namespace GlobalTheory.NormSurjMod
theorem _root_.solution [IsNoetherianRing R] (σ : R →+* R) (K I : Ideal R) (hKI : K ≤ I)
    (hIK : I ≤ K.radical) (h : NormOnto σ K) : NormOnto σ I := by
  rintro u hu ⟨v, hv⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (u * v - 1) ^ n ∈ K := hIK hv
  have hunit : ∃ v', u * v' - 1 ∈ K := by
    refine ⟨v * ∑ i ∈ Finset.range n, (1 - u * v) ^ i, ?_⟩
    have e : u * (v * ∑ i ∈ Finset.range n, (1 - u * v) ^ i) - 1 = -(1 - u * v) ^ n := by
      have := mul_neg_geom_sum (1 - u * v) n
      linear_combination this
    rw [e]
    have : (1 - u * v) ^ n = (-1) ^ n * (u * v - 1) ^ n := by rw [← mul_pow]; ring
    rw [this]; exact K.neg_mem (K.mul_mem_left _ hn)
  obtain ⟨x, hx⟩ := h u hu hunit
  exact ⟨x, hKI hx⟩
end GlobalTheory.NormSurjMod
