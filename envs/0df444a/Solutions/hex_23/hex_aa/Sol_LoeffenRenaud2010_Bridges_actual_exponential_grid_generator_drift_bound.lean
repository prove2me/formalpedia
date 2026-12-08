-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_exponential_grid_generator_drift_bound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T15:28:51.831367+00:00
-- url     : https://prove2.me/submissions/eaf857da-a6df-43c5-9535-ebe8b6059f04

import Theorems.hex_ed.hex_8d.Thm_LoeffenRenaud2010_Bridges_finite_exponential_uniform_generator_increment
import Theorems.hex_dd.hex_86.Thm_AvramDividend_Classical_avram_wave4_01_finite_exponential_generator_linear
import Theorems.hex_e6.hex_51.Thm_AvramDividend_Classical_generator_exp_eq_psi
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal Topology BigOperators
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (N : ℕ) (c : ℕ → ℝ) (q B ε δ : ℝ) (hδ : 0 < δ)
    (hHJB : ∀ z ∈ Icc 0 B,
      X.generator (fun z => ∑ i ∈ Finset.range N, c i*Real.exp ((i:ℝ)*z)) z -
        q*(∑ i ∈ Finset.range N, c i*Real.exp ((i:ℝ)*z)) ≤ ε) :
    ∀ᶠ h : ℝ in 𝓝[>] (0:ℝ), ∀ z ∈ Icc 0 B,
      (∑ i ∈ Finset.range N, c i*Real.exp ((i:ℝ)*z)*
        (Real.exp (h*(X.ψ (i:ℝ)-q))-1)) ≤ h*(ε+δ) := by
  let I := Finset.range N
  let θ := fun i : ℕ => (i:ℝ)
  let b := fun i => X.ψ (θ i)-q
  let p := fun z => ∑ i ∈ I, c i*Real.exp (θ i*z)
  have hp : ∀ i ∈ I, 0 ≤ θ i := fun i _ => Nat.cast_nonneg i
  have H := LoeffenRenaud2010.Bridges.finite_exponential_uniform_generator_increment I c θ b hp B δ hδ
  have hG (z : ℝ) : ∑ i ∈ I, c i*Real.exp (θ i*z)*b i = X.generator p z-q*p z := by
    obtain ⟨_,hg⟩ := avram_wave4_01_finite_exponential_generator_linear X I c θ hp z
    dsimp [p]
    rw [hg,Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [generator_exp_eq_psi X (θ i) z]
    dsimp [b]
    ring
  filter_upwards [H,self_mem_nhdsWithin] with h hh hpos
  intro z hz
  have hErr := (abs_le.mp (hh z hz.2)).2
  have hH := hHJB z hz
  change X.generator p z-q*p z ≤ ε at hH
  have hs : (∑ i ∈ I, c i*Real.exp (θ i*z)*((Real.exp (b i*h)-1)/h)) ≤ ε+δ := by
    simp only [mul_sub,Finset.sum_sub_distrib,hG] at hErr
    linarith
  have hpos' : 0 < h := hpos
  have heq : (∑ i ∈ I, c i*Real.exp (θ i*z)*((Real.exp (b i*h)-1)/h)) =
      (∑ i ∈ I, c i*Real.exp (θ i*z)*(Real.exp (h*b i)-1))/h := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    rw [mul_div_assoc, mul_comm h (b i)]
  rw [heq] at hs
  change (∑ i ∈ I, c i*Real.exp (θ i*z)*(Real.exp (h*b i)-1)) ≤ h*(ε+δ)
  simpa only [mul_comm h] using (div_le_iff₀ hpos').mp hs
