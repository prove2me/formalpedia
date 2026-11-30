-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_NormLemmaProof_powerSum_growth_899df1669c24
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:57:51.51665+00:00
-- url     : https://prove2.me/submissions/a78632e0-16d9-4dbe-8ebc-930948d838ad

import Mathlib
import Definitions.hex_6c.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsShare
import Definitions.hex_7a.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PNormLemmaX
import Theorems.hex_04.hex_82.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_NormLemmaProof_normSq_nonneg_ad8122931874
import Theorems.hex_01.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_NormLemmaProof_normSq_smul_e76505b6bdae
import Theorems.hex_61.hex_f3.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_NormLemmaProof_rpow_half_le_be627b8c4e0d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open Filter Topology Metric Set
noncomputable section
open GroundTheory.Heights₂.Heights.EffectiveHS.NormLemmaProof
variable {n : ℕ} {MS : Type} [TopologicalSpace MS]
namespace GroundTheory.Heights₂.Heights.EffectiveHS.NormLemmaProof
theorem _root_.solution {z : MS → (Fin n → ℂ)} {B : Set (Fin n → ℂ)} {δ : ℕ} {u : MS → ℂ}
    {C : ℝ} {m : ℕ} (hcov : IsCoveringOfDegree z B δ)
    (hgrowth : ∀ p, ‖u p‖ ≤ C * (1 + normSq (z p)) ^ ((m : ℝ) / 2)) (v : Fin n → ℂ) (j : ℕ)
    (t : ℂ) (ht : t • v ∈ B) :
    ‖∑ᶠ q ∈ z ⁻¹' {t • v}, u q ^ j‖ ≤
      (δ * max C 0 ^ j * (1 + Real.sqrt (normSq v)) ^ (m * j)) * (1 + ‖t‖) ^ (m * j) := by
  obtain ⟨-, -, hdeg⟩ := hcov
  have hfin : (z ⁻¹' {t • v}).Finite := Set.finite_of_encard_eq_coe (hdeg _ ht)
  have hcard : hfin.toFinset.card = δ := by
    have h1 := hfin.encard_eq_coe_toFinset_card
    rw [hdeg _ ht] at h1
    exact_mod_cast h1.symm
  set s := Real.sqrt (normSq v) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hK : normSq v = s ^ 2 := (Real.sq_sqrt (normSq_nonneg v)).symm
  set b := (1 + s) * (1 + ‖t‖) with hb
  have hb0 : 0 ≤ b := by positivity
  have hterm : ∀ q ∈ hfin.toFinset, ‖u q ^ j‖ ≤ max C 0 ^ j * b ^ (m * j) := by
    intro q hq
    rw [Set.Finite.mem_toFinset] at hq
    have hzq : z q = t • v := hq
    rw [norm_pow, pow_mul, ← mul_pow]
    gcongr
    calc ‖u q‖ ≤ C * (1 + normSq (z q)) ^ ((m : ℝ) / 2) := hgrowth q
      _ ≤ max C 0 * (1 + normSq (z q)) ^ ((m : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _)
            (Real.rpow_nonneg (by linarith [normSq_nonneg (z q)]) _)
      _ ≤ max C 0 * b ^ m := by
          gcongr
          apply rpow_half_le (by linarith [normSq_nonneg (z q)]) hb0
          rw [hzq, normSq_smul, hK, hb]
          have hτ := norm_nonneg t
          nlinarith [mul_nonneg hs0 hτ, mul_nonneg (mul_nonneg hs0 hτ) hs0,
            mul_nonneg (mul_nonneg hs0 hτ) hτ, sq_nonneg (s + ‖t‖), sq_nonneg (s * ‖t‖)]
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  calc ‖∑ q ∈ hfin.toFinset, u q ^ j‖ ≤ ∑ q ∈ hfin.toFinset, ‖u q ^ j‖ := norm_sum_le _ _
    _ ≤ hfin.toFinset.card • (max C 0 ^ j * b ^ (m * j)) := Finset.sum_le_card_nsmul _ _ _ hterm
    _ = _ := by rw [hcard, nsmul_eq_mul, hb, mul_pow]; ring
end GroundTheory.Heights₂.Heights.EffectiveHS.NormLemmaProof
