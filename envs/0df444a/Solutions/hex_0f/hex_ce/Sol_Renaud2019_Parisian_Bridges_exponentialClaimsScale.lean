-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.exponentialClaimsScale
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:10:26.237019+00:00
-- url     : https://prove2.me/submissions/ce471e0f-9289-4d39-b814-e9882ddca421

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_83.hex_29.Thm_AvramDividend_Classical_continuousOn_Ioi_eq_of_laplace_eq_signed
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕)
    (d lam μ : ℝ) (hmodel : ExponentialClaims L d lam μ)
    (W : ℝ → ℝ) (hW : IsScaleFunction L 0 W) :
    let k := μ-lam/d
    ∀ x ≥ 0, W x = μ/(d*k)-lam/(d^2*k)*Real.exp (-k*x) := by
  obtain ⟨hd, hlam, hμ, hnet, _, _, hψ⟩ := hmodel
  let k := μ-lam/d
  have hk : 0 < k := sub_pos.mpr ((div_lt_iff₀ hd).mpr (by simpa [mul_comm] using hnet))
  let a := μ/(d*k)
  let c := lam/(d^2*k)
  let E (x : ℝ) := a-c*Real.exp (-k*x)
  have he : Continuous E := by dsimp [E]; fun_prop
  have hψform (s : ℝ) (hs : 0 < s) : L.ψ s = d*s*(s+k)/(μ+s) := by
    rw [hψ s hs.le]
    have hm : μ+s ≠ 0 := ne_of_gt (add_pos hμ hs)
    dsimp [k]
    field_simp [hd.ne', hm]
    <;> ring
  have hpos : ∀ x > 0, W x = E x := by
    apply continuousOn_Ioi_eq_of_laplace_eq_signed W E 0
      (hW.2.2.1.mono Ioi_subset_Ici_self) he.continuousOn
    intro s hs
    have hsum : 0 < s+k := add_pos hs hk
    have hpsi : 0 < L.ψ s := by rw [hψform s hs]; positivity
    obtain ⟨hwi, hwv⟩ := hW.2.2.2.2 s hs.le hpsi
    have h0 : IntegrableOn (fun y : ℝ => Real.exp (-s*y)) (Ioi 0) :=
      exp_neg_integrableOn_Ioi _ hs
    have h1 : IntegrableOn (fun y : ℝ => Real.exp (-(s+k)*y)) (Ioi 0) :=
      exp_neg_integrableOn_Ioi _ hsum
    have ht (y : ℝ) : Real.exp (-s*y) * E y =
        a*Real.exp (-s*y)-c*Real.exp (-(s+k)*y) := by
      unfold E
      rw [show -(s+k)*y = -s*y + -k*y by ring, Real.exp_add, mul_sub]
      ring
    have hv (r : ℝ) (hr : 0 < r) :
        (∫ y in Ioi (0 : ℝ), Real.exp (-r*y)) = r⁻¹ := by
      rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hr)]
      simp
    have heLap : (∫ y in Ioi (0 : ℝ), Real.exp (-s*y)*E y) = a/s - c/(s+k) := by
      simp only [ht]
      rw [integral_sub (h0.const_mul _) (h1.const_mul _), integral_const_mul, integral_const_mul,
        hv s hs, hv (s+k) hsum]
      simp only [div_eq_mul_inv]
    refine ⟨by simpa only [neg_mul] using hwi, ?_, ?_⟩
    · simp only [ht]
      exact (h0.const_mul _).sub (h1.const_mul _)
    · rw [heLap]
      rw [sub_zero, hψform s hs] at hwv
      simp only [neg_mul] at hwv ⊢
      rw [hwv]
      dsimp only [a, c]
      have hm : μ+s ≠ 0 := ne_of_gt (add_pos hμ hs)
      field_simp [hd.ne', hs.ne', hk.ne', hsum.ne', hm]
      dsimp [k]
      field_simp [hd.ne']
      <;> ring
  change ∀ x : ℝ, 0 ≤ x → W x = E x
  intro x hx
  rcases eq_or_lt_of_le hx with h | h
  · subst x
    have h₁ := (hW.2.2.1 0 (show (0:ℝ) ∈ Ici 0 from Set.mem_Ici.mpr le_rfl)).mono Ioi_subset_Ici_self
    have h₂ : ContinuousWithinAt E (Ioi 0) 0 := he.continuousAt.continuousWithinAt
    have ha : W =ᶠ[𝓝[>] (0:ℝ)] E := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact hpos y hy
    exact tendsto_nhds_unique h₁ (h₂.congr' ha.symm)
  · exact hpos x h
