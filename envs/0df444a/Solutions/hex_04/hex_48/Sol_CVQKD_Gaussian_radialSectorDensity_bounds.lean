-- Prove2me | solution 1 for CVQKD.Gaussian.radialSectorDensity_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:09.321484+00:00
-- url     : https://prove2.me/submissions/f29b628d-20cd-43c2-9f2d-b21abb414e0e

import Definitions.hex_5c.hex_38.Def_CVQKD_Gaussian_BetaBinomial
import Definitions.hex_72.hex_9d.Def_CVQKD_Gaussian_RadialTail
import Definitions.hex_4b.hex_5f.Def_CVQKD_Gaussian_SectorEnvelope

noncomputable section

section
/-! # The p=q=2 scalar radial-tail theorem

The integrand is the literal degree probability times the radial density in
Section 3 of the manuscript. Integrability, singular endpoint cancellation,
finite-sum integration, the union bound and exact beta normalization are proved.
The result includes the literal half-open omitted domain and the exact original
prefactor. No coherent-state resolution or operator theorem is assumed here.
-/

open MeasureTheory Set Filter
open scoped BigOperators
namespace CVQKD.Gaussian

/-- Cancellation is proved only inside the domain, where denominators do not vanish. -/
private theorem radialSectorDensity_eq {n : ℕ} (hn : 4 ≤ n) (k : ℕ)
    {z : ℝ × ℝ} (hz : z ∈ unitSquare) :
    radialSectorDensity n k z = (z.1-z.2)^2 * radialMajorant n k z := by
  rcases z with ⟨x,y⟩
  rcases hz with ⟨hx,hy⟩
  have hx0 : 1-x ≠ 0 := ne_of_gt (sub_pos.mpr hx.2)
  have hy0 : 1-y ≠ 0 := ne_of_gt (sub_pos.mpr hy.2)
  have hxp : (1-x)^n = (1-x)^(n-4) * (1-x)^4 := by
    rw [← pow_add]; congr 1; omega
  have hyp : (1-y)^n = (1-y)^(n-4) * (1-y)^4 := by
    rw [← pow_add]; congr 1; omega
  change degreeProbability n k x y * radialDensity n x y = _
  unfold degreeProbability radialDensity
  calc
    _ = (x-y)^2 * (aN n / 2 * ((1-x)^(n-4) * (1-y)^(n-4) *
        ∑ j ∈ Finset.range (k+1), degreeCoefficient n j * degreeCoefficient n (k-j) * x^j * y^(k-j))) := by
      rw [hxp, hyp]
      field_simp
    _ = _ := by
      unfold radialMajorant betaDensity
      congr 2
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring

private theorem radialMajorant_nonneg {n : ℕ} (hn : 4 ≤ n) (k : ℕ)
    {z : ℝ × ℝ} (hz : z ∈ unitSquare) : 0 ≤ radialMajorant n k z := by
  unfold radialMajorant
  apply mul_nonneg (div_nonneg (aN_nonneg hn) (by norm_num))
  apply Finset.sum_nonneg
  intro j hj
  exact mul_nonneg (mul_nonneg (mul_nonneg (by unfold degreeCoefficient; positivity)
    (by unfold degreeCoefficient; positivity)) (betaDensity_nonneg _ _ hz.1.1.le hz.1.2.le))
    (betaDensity_nonneg _ _ hz.2.1.le hz.2.2.le)
end CVQKD.Gaussian
end

/-! # The p=q=2 scalar radial-tail theorem

The integrand is the literal degree probability times the radial density in
Section 3 of the manuscript. Integrability, singular endpoint cancellation,
finite-sum integration, the union bound and exact beta normalization are proved.
The result includes the literal half-open omitted domain and the exact original
prefactor. No coherent-state resolution or operator theorem is assumed here.
-/
open MeasureTheory Set Filter
open scoped BigOperators
open CVQKD
open CVQKD.Gaussian

theorem solution {n : ℕ} (hn : 4 ≤ n) (k : ℕ)
    {z : ℝ × ℝ} (hz : z ∈ unitSquare) :
    0 ≤ radialSectorDensity n k z ∧ radialSectorDensity n k z ≤ radialMajorant n k z := by
  rw [radialSectorDensity_eq hn k hz]
  have hg := radialMajorant_nonneg hn k hz
  have hs : (z.1-z.2)^2 ≤ 1 := by
    rcases hz with ⟨⟨hx0,hx1⟩,⟨hy0,hy1⟩⟩
    nlinarith [sq_nonneg (z.1-z.2)]
  exact ⟨mul_nonneg (sq_nonneg _) hg, by simpa using mul_le_mul_of_nonneg_right hs hg⟩
