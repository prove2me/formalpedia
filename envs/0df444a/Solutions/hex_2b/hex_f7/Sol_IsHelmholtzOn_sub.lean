-- Prove2me | solution 1 for IsHelmholtzOn.sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:32:45.618724+00:00
-- url     : https://prove2.me/submissions/9cc19ed4-b162-4d02-a9cc-4c9c3295f8e6

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
namespace IsHelmholtzOn
theorem _root_.solution {k : ℝ} {ψ φ : ℂ → ℂ} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hψ : IsHelmholtzOn k ψ Ω) (hφ : IsHelmholtzOn k φ Ω) :
    IsHelmholtzOn k (fun z => ψ z - φ z) Ω := by
  refine ⟨hψ.1.sub hφ.1, fun z hz => ?_⟩
  have h1 : ContDiffAt ℝ 2 ψ z := hψ.1.contDiffAt (hΩ.mem_nhds hz)
  have h2 : ContDiffAt ℝ 2 φ z := hφ.1.contDiffAt (hΩ.mem_nhds hz)
  have e : (fun z => ψ z - φ z) = ψ + (-1 : ℂ) • φ := by funext w; simp; ring
  have h3 : ContDiffAt ℝ 2 ((-1 : ℂ) • φ) z := h2.const_smul (-1 : ℂ)
  rw [e, h1.laplacian_add h3, InnerProductSpace.laplacian_smul _ h2]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination hψ.2 z hz - hφ.2 z hz
end IsHelmholtzOn
