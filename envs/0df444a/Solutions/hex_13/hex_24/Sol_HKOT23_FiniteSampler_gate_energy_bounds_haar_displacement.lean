-- Prove2me | solution 1 for HKOT23.FiniteSampler.gate_energy_bounds_haar_displacement
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-08T19:22:33.65877+00:00
-- url     : https://prove2.me/submissions/f9ab3a17-08c6-44f6-bc8e-605d236d6d9f

import Mathlib

set_option autoImplicit false
set_option linter.all false

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private def wordAction (gates : List (E →ₗᵢ[ℂ] E)) (x : E) : E :=
  gates.foldr (fun g y => g y) x

private theorem word_displacement (gates : List (E →ₗᵢ[ℂ] E)) (x : E) (D : ℝ)
    (hD : ∀ g ∈ gates, ‖g x - x‖ ≤ D) :
    ‖wordAction gates x - x‖ ≤ gates.length * D := by
  induction gates with
  | nil => simp [wordAction]
  | cons g gates ih =>
      have htail := ih fun f hf => hD f (List.mem_cons_of_mem _ hf)
      have hg := hD g (by simp)
      change ‖g (wordAction gates x) - x‖ ≤ ((g :: gates).length:ℝ) * D
      calc
        ‖g (wordAction gates x) - x‖ =
            ‖g (wordAction gates x) - g x + (g x-x)‖ := by congr 1; abel
        _ ≤ ‖g (wordAction gates x) - g x‖ + ‖g x-x‖ := norm_add_le _ _
        _ ≤ gates.length*D + D := by
          rw [← map_sub, LinearIsometry.norm_map]
          exact add_le_add htail hg
        _ = _ := by simp [Nat.cast_add]; ring


open MeasureTheory

theorem solution {ι : Type*} [MeasurableSpace ι] (μ : Measure ι) [IsProbabilityMeasure μ]
    [CompleteSpace E] (gates : Finset (E →ₗᵢ[ℂ] E))
    (x : E) (u : ι → E →ₗᵢ[ℂ] E) (L : ℕ) (ε : ℝ)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1) (hint : Integrable (fun i => u i x) μ)
    (hzero : ∫ i, u i x ∂μ = 0)
    (happrox : ∀ i, ∃ word : List (E →ₗᵢ[ℂ] E),
      word.length ≤ L ∧ (∀ g ∈ word, g ∈ gates) ∧
        ‖u i x - word.foldr (fun g y => g y) x‖ ≤ ε*‖x‖) :
    (1-ε)^2 * ‖x‖^2 ≤ (L:ℝ)^2 * (∑ g ∈ gates, ‖g x - x‖^2) := by
  let S := ∑ g ∈ gates, ‖g x - x‖^2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hmove (g : E →ₗᵢ[ℂ] E) (hg : g ∈ gates) : ‖g x - x‖ ≤ Real.sqrt S :=
    (Real.le_sqrt (norm_nonneg _) hS).mpr (Finset.single_le_sum (f := fun k => ‖k x - x‖^2) (fun _ _ => sq_nonneg _) hg)
  have hdisp (i : ι) : ‖u i x-x‖ ≤ ε*‖x‖+L*Real.sqrt S := by
    obtain ⟨word, hlen, hmem, hεword⟩ := happrox i
    calc
      ‖u i x-x‖ = ‖u i x-wordAction word x+(wordAction word x-x)‖ := by congr 1; abel
      _ ≤ ‖u i x-wordAction word x‖+‖wordAction word x-x‖ := norm_add_le _ _
      _ ≤ ε*‖x‖+L*Real.sqrt S := add_le_add hεword
        ((word_displacement word x _ fun g hg => hmove g (hmem g hg)).trans
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) (Real.sqrt_nonneg S)))
  have hprob : μ.real Set.univ = 1 := by simp
  have hI : ∫ i, (u i x-x) ∂μ = -x := by
    rw [integral_sub hint (integrable_const x), hzero, integral_const,hprob,
      one_smul,zero_sub]
  have hbound := norm_integral_le_of_norm_le_const (μ := μ) (Filter.Eventually.of_forall hdisp)
  rw [hI,norm_neg,hprob,mul_one] at hbound
  have H : (1-ε)*‖x‖ ≤ L*Real.sqrt S := by linarith
  calc
    _ = ((1-ε)*‖x‖)^2 := by ring
    _ ≤ ((L:ℝ)*Real.sqrt S)^2 := pow_le_pow_left₀ (by positivity) H 2
    _ = _ := by rw [mul_pow,Real.sq_sqrt hS]

end
