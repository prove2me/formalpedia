-- Prove2me | solution 1 for DynMomentum.ShortHorizon.eq_A14_omegaHat_pos
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-12-03T17:03:42.282699+00:00
-- url     : https://prove2.me/submissions/580c586d-14d3-42a1-beee-41491fdceb8f

import Mathlib
import Definitions.hex_de.hex_03.Def_DynMomentum_ShortHorizon_Model

open DynMomentum DynMomentum.ShortHorizon

namespace P2MHole01_d260faa5
theorem solution (P : Params) (T v : ℝ) (hγ1 : P.γ ≥ (1 : ℝ)) : (0 : ℝ) < P.D T v := by
  rw [Params.D]
  have hs : Real.sqrt P.γ ≥ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hγ1
  have hexp : 0 < P.expo T v := by
    simp [Params.expo]
    exact Real.exp_pos _
  have hdiff : 0 ≤ Real.sqrt P.γ - 1 := sub_nonneg.mpr hs
  have hfirst : 0 ≤ (Real.sqrt P.γ - 1) * P.expo T v := mul_nonneg hdiff hexp.le
  have hsqrt_pos : 0 < Real.sqrt P.γ := lt_of_lt_of_le zero_lt_one hs
  have hsecond : 0 < Real.sqrt P.γ + 1 := add_pos hsqrt_pos zero_lt_one
  exact add_pos_of_nonneg_of_pos hfirst hsecond
end P2MHole01_d260faa5

/-- If `γ ≥ 1`, the Riccati denominator is positive for **every** `v`: the coefficient
`√γ − 1` is `≥ 0` and `e^{…} > 0`, so `D = (√γ−1)e^{…} + (√γ+1) ≥ √γ+1 > 0`. -/
lemma D_pos_ge1 (P : Params) (T v : ℝ) (hγ1 : P.γ ≥ 1) : 0 < P.D T v := by
  (first | exact P2MHole01_d260faa5.solution P T v hγ1 | (apply P2MHole01_d260faa5.solution <;> assumption))

namespace P2MHole02_4610f61f
theorem solution (P : Params) (hP : P.Standing) (T : ℝ) (hγ : P.γ < (1 : ℝ)) :
  StrictMono fun (v : ℝ) => P.D T v := by
  obtain ⟨hα, _, _, hτ, hγ0⟩ := hP
  have hd : 0 < Real.sqrt P.γ * P.τ := by positivity
  have hinv : 0 < (Real.sqrt P.γ * P.τ)⁻¹ := by positivity
  have hsgn : Real.sqrt P.γ - 1 < 0 := by
    rw [sub_lt_zero]
    exact (Real.sqrt_lt (le_of_lt hγ0) zero_le_one).mpr (by norm_num; exact hγ)
  intro v1 v2 hv
  have hTv : T - v2 < T - v1 := by linarith
  have h1 : 2 * P.α * (T - v2) < 2 * P.α * (T - v1) :=
    mul_lt_mul_of_pos_left hTv (by positivity)
  have hA : 2 * P.α * (T - v2) / (Real.sqrt P.γ * P.τ) <
           2 * P.α * (T - v1) / (Real.sqrt P.γ * P.τ) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_lt_mul_of_pos_right h1 hinv
  have hE : Real.exp (2 * P.α * (T - v2) / (Real.sqrt P.γ * P.τ)) <
            Real.exp (2 * P.α * (T - v1) / (Real.sqrt P.γ * P.τ)) :=
    Real.exp_lt_exp.mpr hA
  simp only [Params.D, Params.expo]
  linarith [mul_lt_mul_of_neg_left hE hsgn]
end P2MHole02_4610f61f

-- riskiest
/-- If `γ < 1` (Standing: `α, τ, γ > 0`), then `v ↦ D(T, v)` is strictly increasing: for
`w1 < w2` one has `e^{2α(T−w2)/(√γ τ)} < e^{2α(T−w1)/(√γ τ)}`, and multiplying by the
negative coefficient `√γ − 1` flips the inequality back, so `D(T, w1) < D(T, w2)`.
This propagates the admissibility condition `0 < D T 0` to all later times. -/
lemma D_increasing_lt1 (P : Params) (hP : P.Standing) (T : ℝ) (hγ : P.γ < 1) :
    StrictMono (fun v => P.D T v) := by
  (first | exact P2MHole02_4610f61f.solution P hP T hγ | (apply P2MHole02_4610f61f.solution <;> assumption))

namespace P2MHole03_ff5240f6
theorem solution (P : Params) (hP : P.Standing) (T v : ℝ) (hDv : (0 : ℝ) < P.D T v) :
  (0 : ℝ) < C0 P T v := by
  have hα : 0 < P.α := hP.1
  have hσ : 0 < P.σ := hP.2.2.1
  have hτ : 0 < P.τ := hP.2.2.2.1
  have hγ : 0 < P.γ := hP.2.2.2.2
  unfold C0
  apply div_pos
  · -- numerator: α² · (expo + 1) > 0
    have hexp : 0 < P.expo T v := by
      dsimp [Params.expo]
      exact Real.exp_pos (2 * P.α * (T - v) / (Real.sqrt P.γ * P.τ))
    have hsum : 0 < P.expo T v + 1 := by linarith [hexp]
    exact mul_pos (pow_pos hα 2) hsum
  · -- denominator: γ√γ·σ²·τ²·D > 0
    have h1 : 0 < P.γ * Real.sqrt P.γ := mul_pos hγ (Real.sqrt_pos.mpr hγ)
    have h2 : 0 < (P.γ * Real.sqrt P.γ) * P.σ ^ 2 := mul_pos h1 (pow_pos hσ 2)
    have h3 : 0 < ((P.γ * Real.sqrt P.γ) * P.σ ^ 2) * P.τ ^ 2 := mul_pos h2 (pow_pos hτ 2)
    exact mul_pos h3 hDv
end P2MHole03_ff5240f6

/-- With Standing and a positive denominator, `C0(T, v) > 0`: the numerator
`α²(e^{…}+1)` and the constant factor `γ√γ σ² τ²` are all positive. -/
lemma C0_pos (P : Params) (hP : P.Standing) (T v : ℝ) (hDv : 0 < P.D T v) : 0 < C0 P T v := by
  (first | exact P2MHole03_ff5240f6.solution P hP T v hDv | (apply P2MHole03_ff5240f6.solution <;> assumption))

/-- (A.14) (Li & Liu 2022, p. 28): under the admissibility condition `D(T, 0) > 0`, the weight
density `ω̂ᵤ` is positive for `u ∈ [-τ, -τ + T]`. -/
theorem solution (P : Params) (hP : P.Standing) (T : ℝ) (hT0 : 0 ≤ T)
    (hTτ : T ≤ P.τ) (hD : 0 < P.D T 0) :
    ∀ u ∈ Set.Icc (-P.τ) (-P.τ + T), 0 < omegaHat P T u := by
  intro u hu
  have hα0 : 0 < P.α := hP.1
  have hσ0 : 0 < P.σ := hP.2.2.1
  have hγ0 : 0 < P.γ := hP.2.2.2.2
  have hv0 : 0 ≤ u + P.τ := by linarith [hu.1]
  have hDv : 0 < P.D T (u + P.τ) := by
    by_cases hγ1 : P.γ ≥ 1
    · exact D_pos_ge1 P T (u + P.τ) hγ1
    · by_cases hv : u + P.τ = 0
      · rw [hv]; exact hD
      · exact lt_trans hD
          ((D_increasing_lt1 P hP T (not_le.mp hγ1)) (lt_of_le_of_ne hv0 (Ne.symm hv)))
  have hC : 0 < C0 P T (u + P.τ) := C0_pos P hP T (u + P.τ) hDv
  have hpref : 0 < P.γ * P.σ ^ 2 / P.α := div_pos (mul_pos hγ0 (sq_pos_of_pos hσ0)) hα0
  unfold omegaHat
  exact mul_pos (mul_pos hpref hC) (Real.exp_pos _)
