-- Prove2me | solution 1 for SwitchbackFLD.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:51:17.869774+00:00
-- url     : https://prove2.me/submissions/ed956538-4e90-4f2b-916d-3a6a705d03b6

import Theorems.hex_83.hex_f9.Thm_SwitchbackFLD_two_price_fixed_gap_limits
open Filter Topology SwitchbackFLD

private theorem shifted_slope (D : ℝ → ℝ) (p a : ℝ) (hd : DifferentiableAt ℝ D p) :
    Tendsto (fun e => (D (p + a * e) - D (p - e)) / e) (𝓝[>] 0) (𝓝 ((a + 1) * deriv D p)) := by
  have h₁ : HasDerivAt (fun e : ℝ => p + a * e) a 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul a).const_add p)
  have h₂ : HasDerivAt (fun e : ℝ => p - e) (-1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_sub p)
  have ha := (hd.hasDerivAt.comp_of_eq 0 h₁ (by simp)).sub
    (hd.hasDerivAt.comp_of_eq 0 h₂ (by simp))
  have h := ha.tendsto_slope_zero.mono_left (nhdsWithin_mono _ (show Set.Ioi (0:ℝ) ⊆ {0}ᶜ from fun x hx => ne_of_gt hx))
  simpa [Function.comp_def, div_eq_inv_mul, smul_eq_mul,add_mul,mul_add,mul_comm] using h

theorem solution (V pstar q γ : ℝ) (hp : 0 < pstar) (hq : 0 < q ∧ q < 1) (P : Population)
    (hP : IsModel V P) (hγ : ∀ ω, P.pat ω = γ) (hA1 : ∃ Γ, Assumption1 Γ P)
    (hA2 : Assumption2 P) (hA3 : ∃ ϵ0 d0 ρ : ℝ, 0 < ϵ0 ∧ Assumption3 pstar ϵ0 d0 ρ P)
    (hmeas : ∀ ϵ δ : ℝ, 0 < ϵ → (∀ i, 0 ≤ twoS pstar ϵ i) → 0 < δ → δ < 1 →
      SalesMeasurable (twoS pstar ϵ) (twoQ q) δ P) :
    ∃ lim1 : ℝ → ℝ,
      (∀ᶠ ϵ in 𝓝[>] (0 : ℝ),
        (∀ᶠ δ in 𝓝[>] (0 : ℝ), SwIntegrable (twoQ q) δ (naiveTotal pstar q P ϵ δ)) ∧
        Tendsto (fun δ => swExp (twoQ q) δ (naiveTotal pstar q P ϵ δ)) (𝓝[>] 0) (𝓝 (lim1 ϵ))) ∧
      Tendsto lim1 (𝓝[>] 0) (𝓝 ((1 / q + γ / (1 - γ)) * demandGradient P pstar)) := by
  let a := γ / (1 - γ) * q
  let L := fun e => (avgDemand P (pstar + a * e) - avgDemand P (pstar - e)) / e
  refine ⟨(fun e => L e / q), ?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hp)] with e he hep
    exact (two_price_fixed_gap_limits V pstar q γ hp hq P hP hγ hA1 hA2 hA3 hmeas e he hep).1
  · have h := shifted_slope (avgDemand P) pstar a (hA2.2.1 pstar)
    have eq : ((a + 1) * deriv (avgDemand P) pstar) / q =
        (1 / q + γ / (1 - γ)) * demandGradient P pstar := by
      unfold a demandGradient
      rw [add_mul, add_mul, add_div, one_mul]
      field_simp [hq.1.ne', -sub_eq_add_neg] <;> ring
    rw [← eq]
    exact h.div_const q
