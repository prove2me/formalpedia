-- Prove2me | solution 1 for inner_greenOp_weightLp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:15:12.55427+00:00
-- url     : https://prove2.me/submissions/7442bc2b-3ee3-4af1-9852-c3c9cc332401

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_d0.hex_be.Thm_inner_greenOp

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {a : ℂ → ℝ} {A : ℝ}
theorem _root_.solution (hw : WeightOK a A) {ψ : ℂ → ℝ}
    (hψ : ψ ∈ testFunctions (ball (0 : ℂ) 1)) :
    ⟪greenOp hw.meas hw.bound (weightLp hw hψ), weightLp hw hψ⟫_ℝ =
      formB (fun x => a x ^ 2 * ψ x) (fun x => a x ^ 2 * ψ x) := by
  have hae := (memLp_weight_test hw hψ).coeFn_toLp
  rw [inner_greenOp, formB]
  have hg : greenPotD (fun η => a η * (weightLp hw hψ) η) = greenPotD (fun x => a x ^ 2 * ψ x) :=
    greenPotD_congr_ae (by filter_upwards [hae] with x hx; rw [weightLp, hx]; ring)
  rw [hg]
  refine integral_congr_ae ?_
  filter_upwards [hae] with x hx
  rw [weightLp, hx]; ring
