-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_band_physical_dividend_cost_algebra
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T07:44:54.650274+00:00
-- url     : https://prove2.me/submissions/b0c9b968-eff4-4861-915e-941626b7a9a0

import Mathlib
import Theorems.hex_db.hex_cd.Thm_AvramDividend_Classical_avram_locmoll_band_uniform_grid_properties
import Theorems.hex_02.hex_cb.Thm_AvramDividend_Classical_avram_locmoll_band_grid_corrected_value_cost
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (C : ℝ≥0∞) (hC : 0 < C)
    (x : ℝ) (hx : 0 < x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (T : ℝ) (hT : 0 ≤ T)
    (δ R : ℝ) (hδ : 0 < δ) (hδx : δ < x) (hxR : x < R)
    (θ : Ω → ℝ≥0)
    (hθle : ∀ ω, θ ω ≤ T.toNNReal)
    (hprefix : ∀ ω t, t < θ ω →
      x + X.X t ω - rightLimit D t ω ∈ Icc δ R)
    (hstop : IsStoppingTime 𝓕.rightCont (fun ω => (θ ω : WithTop ℝ≥0)))
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g)
    (hNonneg : ∀ y : ℝ, 0 ≤ g y)
    (hZero : ∀ y : ℝ, y ≤ 0 → g y = 0)
    (hGrad : ∀ y : ℝ, δ ≤ y → 1 ≤ deriv g y)
    (hGen : ∀ y : ℝ, δ ≤ y → ENNReal.ofReal y ≤ C →
      X.GeneratorIntegrable g y ∧ X.generator g y - q * g y ≤ 0)
    (hSec : ∀ a b : ℝ, δ ≤ b → b ≤ a →
      a - b ≤ g a - g b)
    (hLoss : ∀ a b : ℝ, 0 ≤ b → b ≤ a →
      a - b ≤ g a - g b + δ)
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (ω : Ω) (a b c : ℕ → ℝ → ℝ) :
    let v : ℕ → ℕ → ℝ≥0 := fun n i =>
      min ((i : ℝ≥0) * T.toNNReal / ((m n : ℝ≥0) + 1)) (θ ω)
    let E : ℝ≥0 → ℝ := fun t => Real.exp (-(q * (t : ℝ)))
    let Y : ℝ≥0 → ℝ := fun t => x + X.X t ω - rightLimit D t ω
    let Z : ℕ → ℕ → ℝ := fun n i => x + X.X (v n (i+1)) ω - rightLimit D (v n i) ω
    let S : ℕ → ℕ → ℝ := fun n i => (E (v n (i+1)) - E (v n i)) * g (Y (v n i)) +
      E (v n (i+1)) * (g (Z n i) - g (Y (v n i)))
    let L : ℕ → ℕ → ℝ := fun n i =>
      E (v n (i+1)) * (g (riskProcess X x D (v n (i+1)) ω) - g (Z n i))
    let R' : ℕ → ℕ → ℝ := fun n i =>
      E (v n (i+1)) * (g (Y (v n (i+1))) - g (riskProcess X x D (v n (i+1)) ω))
    let B : ℝ≥0 → ℝ := fun r =>
      if r = θ ω ∧ ¬ (r = 0 ∨ (r : ℝ≥0∞) < ruinTime X x D ω)
      then riskProcess X x D r ω else Y r
    let correction := if θ ω = 0 ∨ (θ ω : ℝ≥0∞) < ruinTime X x D ω then 0 else
      E (θ ω) * (g (riskProcess X x D (θ ω) ω) - g (Y (θ ω)))
    ∀ n, (g (x - rightLimit D 0 ω) - g x) +
      (∑ i ∈ Finset.range (m n+1), (S n i + L n i + R' n i)) + correction -
      (∑ i ∈ Finset.range (m n+1), S n i) =
      -(g x - g (x - rightLimit D 0 ω) + ∑ i ∈ Finset.range (m n+1),
        if v n i < v n (i+1) then E (v n (i+1)) * (g (Z n i) - g (B (v n (i+1)))) else 0) := by 
  dsimp only
  intro n
  let v : ℕ → ℝ≥0 := fun i => min ((i : ℝ≥0) * T.toNNReal / ((m n : ℝ≥0) + 1)) (θ ω)
  let E : ℝ≥0 → ℝ := fun t => Real.exp (-(q * (t : ℝ)))
  let Y : ℝ≥0 → ℝ := fun t => x + X.X t ω - rightLimit D t ω
  let Z : ℕ → ℝ := fun i => x + X.X (v (i+1)) ω - rightLimit D (v i) ω
  let S : ℕ → ℝ := fun i => (E (v (i+1)) - E (v i)) * g (Y (v i)) +
    E (v (i+1)) * (g (Z i) - g (Y (v i)))
  let L : ℕ → ℝ := fun i => E (v (i+1)) * (g (riskProcess X x D (v (i+1)) ω) - g (Z i))
  let R' : ℕ → ℝ := fun i => E (v (i+1)) * (g (Y (v (i+1))) - g (riskProcess X x D (v (i+1)) ω))
  let W : ℕ → ℝ := fun i => E (v (i+1)) * (g (Z i) - g (Y (v (i+1))))
  obtain ⟨hmono,_,hend⟩ := avram_locmoll_band_uniform_grid_properties T.toNNReal m
  have hv : Monotone v := fun i j hij => min_le_min (hmono n hij) le_rfl
  have h0 : v 0 = 0 := by simp [v]
  have hN : v (m n+1) = θ ω := by
    have he : ((m n+1 : ℕ) : ℝ≥0) * T.toNNReal / ((m n : ℝ≥0)+1) = T.toNNReal := hend n
    change min (((m n+1 : ℕ) : ℝ≥0) * T.toNNReal / ((m n : ℝ≥0)+1)) (θ ω) = θ ω
    rw [he,min_eq_right (hθle ω)]
  have hCost := avram_locmoll_band_grid_corrected_value_cost X x q D hD.1.1 ω (θ ω) g
    v (m n+1) hv h0 hN
  dsimp only at hCost
  have hsum : (∑ i ∈ Finset.range (m n+1), (S i + L i + R' i)) =
      (∑ i ∈ Finset.range (m n+1), S i) - ∑ i ∈ Finset.range (m n+1), W i := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [L,R',W]
    ring
  change (g (x - rightLimit D 0 ω) - g x) +
    (∑ i ∈ Finset.range (m n+1), (S i + L i + R' i)) +
    (if θ ω = 0 ∨ (θ ω : ℝ≥0∞) < ruinTime X x D ω then 0 else
      E (θ ω) * (g (riskProcess X x D (θ ω) ω) - g (Y (θ ω)))) -
    (∑ i ∈ Finset.range (m n+1), S i) = _
  rw [hsum]
  change _ = -(g x - g (x - rightLimit D 0 ω) + _)
  rw [hCost]
  change _ = -(g x - g (x - rightLimit D 0 ω) + ((∑ i ∈ Finset.range (m n+1), W i) -
    (if θ ω = 0 ∨ (θ ω : ℝ≥0∞) < ruinTime X x D ω then 0 else
      E (θ ω) * (g (riskProcess X x D (θ ω) ω) - g (Y (θ ω))))))
  ring
