-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.source_scale_derivative_of_laplace_density
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T11:38:18.714862+00:00
-- url     : https://prove2.me/submissions/102e3def-78ff-4e8e-860b-00fcd636953e

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_9f.hex_40.Thm_AvramDividend_Classical_positive_laplace_interval_primitive_real
import Theorems.hex_fd.hex_bf.Thm_AvramDividend_Classical_continuousOn_Ioi_eq_of_laplace_eq

set_option autoImplicit false
open MeasureTheory Filter Set Topology
open scoped Interval
open Kyprianou.Ch08

/-- Recover the zero-scale derivative from any nonnegative continuous density
with Laplace transform `(β - Φ(0)) / ψ(β)`. This uses no differentiability of
the original scale function and avoids integration by parts at infinity. -/
theorem solution (ψ W G : ℝ → ℝ) (hW : IsQScale ψ 0 W)
    (hGcont : ContinuousOn G (Ici 0))
    (hGnonneg : ∀ x ∈ Ici (0 : ℝ), 0 ≤ G x)
    (hG : ∀ β : ℝ, Phi ψ 0 < β →
      IntegrableOn (fun y : ℝ => Real.exp (-β * y) * G y) (Ioi 0) ∧
      (∫ y in Ioi (0 : ℝ), Real.exp (-β * y) * G y ∂volume) =
        (β - Phi ψ 0) / ψ β) :
    ∀ x : ℝ, 0 < x →
      HasDerivAt W (Phi ψ 0 * W x + G x) x := by
  let φ := Phi ψ 0
  let f : ℝ → ℝ := fun y => Real.exp (-φ * y) * G y
  let H : ℝ → ℝ := fun x => Real.exp (φ * x) * (∫ y in 0..x, f y)
  have hφ : 0 ≤ φ := hW.1.2.1.1
  have hfcont : ContinuousOn f (Ici 0) := by
    exact (by fun_prop : Continuous fun y : ℝ => Real.exp (-φ * y)).continuousOn.mul hGcont
  have hprimDer (x : ℝ) (hx : 0 < x) :
      HasDerivAt (fun u => ∫ y in 0..u, f y) (f x) x := by
    have hF : ContinuousAt f x := hfcont.continuousAt
      (mem_of_superset (Ioi_mem_nhds hx) Ioi_subset_Ici_self)
    exact intervalIntegral.integral_hasDerivAt_right
      ((hfcont.mono fun _ h => h.1).intervalIntegrable_of_Icc hx.le)
      ((hfcont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi x hx)
      hF
  have hder (x : ℝ) (hx : 0 < x) : HasDerivAt H (φ * H x + G x) x := by
    have hexp : HasDerivAt (fun y : ℝ => Real.exp (φ * y)) (Real.exp (φ * x) * φ) x := by
      simpa [id] using ((hasDerivAt_id x).const_mul φ).exp
    have hh := hexp.mul (hprimDer x hx)
    have he : Real.exp (φ * x) * Real.exp (-φ * x) = 1 := by
      rw [← Real.exp_add, show φ * x + -φ * x = 0 by ring, Real.exp_zero]
    have hform : φ * H x + G x =
        Real.exp (φ * x) * φ * (∫ y in 0..x, f y) + Real.exp (φ * x) * f x := by
      dsimp [H, f]
      rw [← mul_assoc (Real.exp (φ * x)) (Real.exp (-φ * x)) (G x), he, one_mul]
      ring
    rw [hform]
    exact hh
  have hHcont : ContinuousOn H (Ioi 0) := fun x hx => (hder x hx).continuousAt.continuousWithinAt
  have hHnonneg (x : ℝ) (hx : 0 < x) : 0 ≤ H x := by
    refine mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg hx.le ?_)
    intro y hy
    exact mul_nonneg (Real.exp_pos _).le (hGnonneg y hy.1)
  have hHlap (β : ℝ) (hβ : φ < β) :
      IntegrableOn (fun x : ℝ => Real.exp (-β * x) * H x) (Ioi 0) ∧
      (∫ x in Ioi (0 : ℝ), Real.exp (-β * x) * H x ∂volume) = (ψ β)⁻¹ := by
    have hfweight (y : ℝ) :
        Real.exp (-((β - φ) * y)) * f y = Real.exp (-β * y) * G y := by
      dsimp [f]
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring
    have hHweight (x : ℝ) : Real.exp (-β * x) * H x =
        Real.exp (-((β - φ) * x)) * (∫ y in 0..x, f y) := by
      dsimp [H]
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring
    have hp := AvramDividend.Classical.positive_laplace_interval_primitive_real f
      (β - φ) (sub_pos.mpr hβ) (by simpa only [hfweight] using (hG β hβ).1)
    simp_rw [← hHweight, hfweight] at hp
    refine ⟨hp.1, ?_⟩
    rw [hp.2, (hG β hβ).2]
    change ((β - φ) / ψ β) / (β - φ) = (ψ β)⁻¹
    simp only [div_eq_mul_inv]
    rw [mul_comm (β - φ) (ψ β)⁻¹, mul_assoc,
      mul_inv_cancel₀ (ne_of_gt (sub_pos.mpr hβ)), mul_one]
  have hEq : ∀ x : ℝ, 0 < x → W x = H x :=
    AvramDividend.Classical.continuousOn_Ioi_eq_of_laplace_eq W H φ
      (hW.2.2.2.1.mono Ioi_subset_Ici_self) hHcont
      (fun x _ => hW.2.2.1 x) hHnonneg (fun β hβ => by
        have h1 := hW.2.2.2.2.2 β (hφ.trans hβ.le) hβ
        have h2 := hHlap β hβ
        exact ⟨h1.1, h2.1, by rw [h1.2, h2.2, sub_zero]⟩)
  intro x hx
  have he : W =ᶠ[𝓝 x] H := Filter.mem_of_superset (Ioi_mem_nhds hx) fun y hy => hEq y hy
  rw [hEq x hx]
  exact (hder x hx).congr_of_eventuallyEq he
