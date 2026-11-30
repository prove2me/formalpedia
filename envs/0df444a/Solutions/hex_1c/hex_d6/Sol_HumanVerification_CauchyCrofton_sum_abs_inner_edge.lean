-- Prove2me | solution 1 for HumanVerification.CauchyCrofton.sum_abs_inner_edge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:26:34.306964+00:00
-- url     : https://prove2.me/submissions/a4b719a0-75b4-4256-b6cb-698dc632d3f9

import Definitions.hex_7f.hex_ff.Def_HumanVerification_CauchyCrofton_PolygonHausdorff
import Definitions.hex_7f.hex_12.Def_HumanVerification_CauchyCrofton_CyclicSum
import Definitions.hex_0f.hex_cc.Def_HumanVerification_CauchyCrofton_PolygonCauchy
import Theorems.hex_fa.hex_56.Thm_HumanVerification_CauchyCrofton_exists_max_vtx
import Theorems.hex_81.hex_5a.Thm_HumanVerification_CauchyCrofton_widthFunction_polyBody
import Theorems.hex_05.hex_de.Thm_HumanVerification_CauchyCrofton_upcrossing_unique
import Theorems.hex_bd.hex_c0.Thm_HumanVerification_CauchyCrofton_cyclic_sum_abs_sub
import Theorems.hex_56.hex_21.Thm_HumanVerification_CauchyCrofton_vtx_periodic


set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
variable {K : Body} {A : AngleSystem}
namespace HumanVerification.CauchyCrofton
theorem _root_.solution (h0 : (0 : Point2) ∈ interior (K : Set Point2))
    {u : Point2} (hu : u ≠ 0) :
    ∑ j ∈ Finset.range A.m,
        |(inner ℝ (vtx K A ((j : ℤ) + 1) - vtx K A (j : ℤ)) u : ℝ)|
      = 2 * NRR.Geometry.ConvexBody.widthFunction (polyBody K A h0) u := by
  obtain ⟨jM, hjM⟩ := exists_max_vtx K A u
  obtain ⟨jN, hjN⟩ := exists_max_vtx K A (-u)
  have hNle : ∀ k : ℤ, (inner ℝ (vtx K A jN) u : ℝ) ≤ (inner ℝ (vtx K A k) u : ℝ) := by
    intro k
    have h := hjN k
    rw [inner_neg_right, inner_neg_right] at h
    linarith
  rw [widthFunction_polyBody h0 hu (M := (inner ℝ (vtx K A jM) u : ℝ))
      (N := (inner ℝ (vtx K A jN) u : ℝ)) hjM ⟨jM, rfl⟩ hNle ⟨jN, rfl⟩]
  have hper : ∀ j : ℤ, (inner ℝ (vtx K A (j + A.m)) u : ℝ) = (inner ℝ (vtx K A j) u : ℝ) := by
    intro j; rw [vtx_periodic]
  have hmain := cyclic_sum_abs_sub (m := A.m) A.m_pos
    (fun j : ℤ => (inner ℝ (vtx K A j) u : ℝ)) hper
    (fun t ht j k hj hj' hk hk' => upcrossing_unique h0 ht hj hj' hk hk')
    (M := (inner ℝ (vtx K A jM) u : ℝ)) (N := (inner ℝ (vtx K A jN) u : ℝ))
    hjM ⟨jM, rfl⟩ hNle ⟨jN, rfl⟩
  rw [← hmain]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_sub_left]
end HumanVerification.CauchyCrofton
