-- Prove2me | solution 1 for FiniteEnergyPlane.hasDerivAt_rotate_of_tendstoUniformlyOn
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-29T23:21:57.875999+00:00
-- url     : https://prove2.me/submissions/5ed600c6-c547-4f12-aaf6-30ccd003f56e

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.hex_40.hex_8f.Thm_FiniteEnergyPlane_hasDerivAt_of_tendstoUniformly_slope



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem hasDerivAt_rotate_of_tendstoUniformlyOn_aux (k : ℤ) (v u : ℂ → ℂ)
    (hv : ContinuousOn v (closedBall 0 1)) (hu : ContinuousOn u (closedBall 0 1))
    (α : ℕ → ℝ) (hα0 : ∀ j, α j ≠ 0) (hα : Tendsto α atTop (𝓝 0))
    (hq : TendstoUniformlyOn (fun j z => (Complex.exp (-((k : ℂ) * α j) * Complex.I) *
        v (Complex.exp ((α j : ℂ) * Complex.I) * z) - v z) / (α j : ℂ)) u atTop (closedBall 0 1)) :
    ∀ z ∈ closedBall (0 : ℂ) 1, HasDerivAt
      (fun a : ℝ => Complex.exp (-((k : ℂ) * a) * Complex.I) * v (Complex.exp ((a : ℂ) * Complex.I) * z))
      (u z) 0 := by
  intro z hz
  have hn : ∀ β : ℝ, ‖Complex.exp (-((k : ℂ) * β) * Complex.I)‖ = 1 := by
    intro β
    have := Complex.norm_exp_ofReal_mul_I (-(k * β))
    push_cast at this
    exact this
  have hmem : ∀ a : ℝ, Complex.exp ((a : ℂ) * Complex.I) * z ∈ closedBall (0 : ℂ) 1 := by
    intro a
    have hz' : ‖z‖ ≤ 1 := by simpa using hz
    simpa [norm_mul, Complex.norm_exp_ofReal_mul_I] using hz'
  have hrot : Continuous fun a : ℝ => Complex.exp ((a : ℂ) * Complex.I) * z := by fun_prop
  have hck : Continuous fun a : ℝ => Complex.exp (-((k : ℂ) * a) * Complex.I) := by fun_prop
  set g : ℝ → ℂ := fun a => Complex.exp (-((k : ℂ) * a) * Complex.I) *
    v (Complex.exp ((a : ℂ) * Complex.I) * z) with hgdef
  set H : ℝ → ℂ := fun a => Complex.exp (-((k : ℂ) * a) * Complex.I) *
    u (Complex.exp ((a : ℂ) * Complex.I) * z) with hHdef
  have hg : Continuous g := hck.mul (hv.comp_continuous hrot hmem)
  have hq' : TendstoUniformly (fun j β => (α j)⁻¹ • (g (β + α j) - g β)) H atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hq ε hε] with j hj β
    have hαc : (α j : ℂ) ≠ 0 := by exact_mod_cast hα0 j
    have e1 : Complex.exp (-((k : ℂ) * ((β + α j : ℝ) : ℂ)) * Complex.I) =
        Complex.exp (-((k : ℂ) * β) * Complex.I) * Complex.exp (-((k : ℂ) * α j) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have e2 : Complex.exp (((β + α j : ℝ) : ℂ) * Complex.I) * z =
        Complex.exp ((α j : ℂ) * Complex.I) * (Complex.exp ((β : ℂ) * Complex.I) * z) := by
      rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    have key : (α j)⁻¹ • (g (β + α j) - g β) = Complex.exp (-((k : ℂ) * β) * Complex.I) *
        ((Complex.exp (-((k : ℂ) * α j) * Complex.I) *
          v (Complex.exp ((α j : ℂ) * Complex.I) * (Complex.exp ((β : ℂ) * Complex.I) * z)) -
          v (Complex.exp ((β : ℂ) * Complex.I) * z)) / (α j : ℂ)) := by
      simp only [hgdef]
      rw [e1, e2, Complex.real_smul]
      push_cast
      field_simp
    rw [key, hHdef, dist_eq_norm]
    simp only
    rw [← mul_sub, norm_mul, hn, one_mul, ← dist_eq_norm]
    exact hj _ (hmem β)
  have := hasDerivAt_of_tendstoUniformly_slope g H hg α hα0 hα hq' 0
  have h0 : H 0 = u z := by simp [H]
  rw [h0] at this
  exact this

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (k : ℤ) (v u : ℂ → ℂ)
    (hv : ContinuousOn v (closedBall 0 1)) (hu : ContinuousOn u (closedBall 0 1))
    (α : ℕ → ℝ) (hα0 : ∀ j, α j ≠ 0) (hα : Tendsto α atTop (𝓝 0))
    (hq : TendstoUniformlyOn (fun j z => (Complex.exp (-((k : ℂ) * α j) * Complex.I) *
        v (Complex.exp ((α j : ℂ) * Complex.I) * z) - v z) / (α j : ℂ)) u atTop (closedBall 0 1)) :
    ∀ z ∈ closedBall (0 : ℂ) 1, HasDerivAt
      (fun a : ℝ => Complex.exp (-((k : ℂ) * a) * Complex.I) * v (Complex.exp ((a : ℂ) * Complex.I) * z))
      (u z) 0 :=
  hasDerivAt_rotate_of_tendstoUniformlyOn_aux k v u hv hu α hα0 hα hq
