-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.positive_concave_derivative_has_origin_reciprocal_limit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T22:18:03.791571+00:00
-- url     : https://prove2.me/submissions/7fffe658-b674-4c7e-8fda-38400e4c6d26

import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.Monotone

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem solution
    (V : ℝ → ℝ) (hC : ConcaveOn ℝ (Ioi 0) V)
    (hD : ∀ q > 0, ∃ d > 0, HasDerivAt V d q) :
    ∃ ρ ≥ 0, Tendsto (fun q => (deriv V q)⁻¹) (𝓝[>] (0:ℝ)) (𝓝 ρ) := by
  have hDiff (q : ℝ) (hq : q ∈ Ioi (0:ℝ)) : DifferentiableAt ℝ V q := by
    obtain ⟨d,_,hd⟩ := hD q hq
    exact hd.differentiableAt
  have hPos (q : ℝ) (hq : 0 < q) : 0 < deriv V q := by
    obtain ⟨d,hd,hdd⟩ := hD q hq
    simpa only [hdd.deriv] using hd
  have hM : MonotoneOn (fun q => (deriv V q)⁻¹) (Ioi (0:ℝ)) :=
    fun q hq r hr hqr => inv_le_inv₀ (hPos q hq) (hPos r hr) |>.2 (hC.antitoneOn_deriv hDiff hq hr hqr)
  let S := (fun q : ℝ => (deriv V q)⁻¹) '' Ioi (0:ℝ)
  have hS : ∀ x ∈ S, 0 ≤ x := by
    rintro _ ⟨q,hq,rfl⟩
    exact (inv_pos.mpr (hPos q hq)).le
  have hNe : S.Nonempty := (nonempty_Ioi (a := (0:ℝ))).image _
  exact ⟨sInf S, le_csInf hNe hS, hM.tendsto_nhdsGT ⟨0,hS⟩⟩
