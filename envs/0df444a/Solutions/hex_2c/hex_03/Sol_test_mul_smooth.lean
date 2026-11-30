-- Prove2me | solution 1 for test_mul_smooth
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:44:16.165406+00:00
-- url     : https://prove2.me/submissions/974ce30f-87ca-4b6b-946e-b67407a0fb8b

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_6c.hex_d6.Thm_DiskNice_contDiffAt

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {ψ : ℂ → ℝ}
theorem _root_.solution (hψ : ψ ∈ testFunctions (ball (0 : ℂ) 1)) {ρ : ℂ → ℝ}
    (hρ : ContDiffOn ℝ (⊤ : ℕ∞) ρ (ball 0 1)) :
    (fun x => ρ x * ψ x) ∈ testFunctions (ball (0 : ℂ) 1) := by
  have hsupp : Function.support (fun x => ρ x * ψ x) ⊆ tsupport ψ := fun z hz =>
    subset_tsupport _ (right_ne_zero_of_mul hz)
  refine ⟨?_, hψ.2.1.mono' hsupp,
    (closure_minimal hsupp (isClosed_tsupport ψ)).trans hψ.2.2⟩
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · exact (hρ.contDiffAt (isOpen_ball.mem_nhds hz)).mul hψ.1.contDiffAt
  · have h : ψ =ᶠ[𝓝 z] fun _ => (0 : ℝ) :=
      notMem_tsupport_iff_eventuallyEq.1 fun h => hz (hψ.2.2 h)
    refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [h] with y hy
    simp [hy]
