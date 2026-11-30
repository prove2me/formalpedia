-- Prove2me | solution 1 for GlobalTheory.MinkowskiExact.card_two_group_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:10:11.9754+00:00
-- url     : https://prove2.me/submissions/456352ae-11e1-41ff-9606-8cb3b3a00bc4

import Mathlib
import Definitions.hex_bf.hex_8b.Def_Formalism_FlagUnipotentLattices_MemOfOrthogonalAnisotropic
import Definitions.hex_26.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardFiniteSubgroupGLIntDvd
import Definitions.hex_10.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardDvdSumTracePow
import Theorems.hex_c5.hex_0b.Thm_GlobalTheory_MinkowskiExact_card_dvd_sum_eval
import Theorems.hex_48.hex_4c.Thm_GlobalTheory_MinkowskiExact_norm_trace_le
import Theorems.hex_77.hex_89.Thm_GlobalTheory_MinkowskiExact_eq_one_of_trace
import Theorems.hex_38.hex_39.Thm_GlobalTheory_MinkowskiExact_two_dvd_sub_trace
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.MinkowskiExact
open Polynomial
namespace GlobalTheory.MinkowskiExact
theorem _root_.solution {H : Type} [Group H] [Fintype H] {n k : ℕ} (ρ : H →* Matrix (Fin n) (Fin n) ℤ)
    (hρ : ∀ g, ρ g = 1 → g = 1) (hk : Fintype.card H = 2 ^ k) : 2 ^ k ∣ 2 ^ n * n.factorial := by
  classical
  have h := card_dvd_sum_eval ρ (∏ i ∈ Finset.range n, (X - C ((n : ℤ) - 2 * (i + 1))))
  rw [Finset.sum_eq_single (1 : H)] at h
  · rw [hk, map_one, Matrix.trace_one, Fintype.card_fin, eval_prod] at h
    have e : ∏ i ∈ Finset.range n, eval (n : ℤ) (X - C ((n : ℤ) - 2 * (i + 1)))
        = ((2 ^ n * n.factorial : ℕ) : ℤ) := by
      rw [← Finset.prod_range_add_one_eq_factorial]
      push_cast
      rw [← Finset.card_range n, ← Finset.prod_const, Finset.card_range, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by simp
    rw [e] at h
    exact_mod_cast h
  · intro g _ hg
    have hp : ρ g ^ 2 ^ k = 1 := by rw [← map_pow, ← hk, pow_card_eq_one, map_one]
    let A : Matrix (Fin n) (Fin n) ℂ := (Int.castRingHom ℂ).mapMatrix (ρ g)
    have hA : A ^ 2 ^ k = 1 := by simp only [A]; rw [← map_pow, hp, map_one]
    have hAt : A.trace = ((ρ g).trace : ℂ) := by simp [A, Matrix.trace]
    have h1 := norm_trace_le A (by positivity) hA
    rw [hAt, Complex.norm_intCast] at h1
    have h1' : |(ρ g).trace| ≤ n := by exact_mod_cast h1
    have h2 : (ρ g).trace ≠ n := by
      intro h2
      have h3 := eq_one_of_trace A (by positivity) hA (by rw [hAt, h2]; simp)
      apply hg
      apply hρ
      apply Matrix.map_injective (f := (Int.castRingHom ℂ : ℤ → ℂ)) Int.cast_injective
      have h4 : (ρ g).map (Int.castRingHom ℂ) = 1 := h3
      simp only [h4]
      exact (Matrix.map_one _ (map_zero _) (map_one _)).symm
    obtain ⟨c, hc⟩ := two_dvd_sub_trace (ρ g) hp
    obtain ⟨h5, h6⟩ := abs_le.1 h1'
    rw [eval_prod]
    refine Finset.prod_eq_zero (i := (c - 1).toNat) (Finset.mem_range.2 (by omega)) ?_
    rw [eval_sub, eval_X, eval_C]
    omega
  · simp
end GlobalTheory.MinkowskiExact
