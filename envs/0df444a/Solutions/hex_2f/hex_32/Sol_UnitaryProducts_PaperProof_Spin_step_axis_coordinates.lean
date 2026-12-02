-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.step_axis_coordinates
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:27:39.796169+00:00
-- url     : https://prove2.me/submissions/7250c511-a51d-4a6d-a319-46313fde8d7e

module
public import Definitions.hex_35.hex_68.Def_UnitaryProducts_PaperProof_SpinRemainders
public import Definitions.hex_2f.hex_d3.Def_UnitaryProducts_PaperProof_SpinUniform
public import Theorems.hex_4d.hex_38.Thm_UnitaryProducts_PaperProof_Spin_axis_arctan_coordinates


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Set Filter Asymptotics Complex Matrix
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Paper
open UnitaryProducts UnitaryProducts.PaperProof UnitaryProducts.PaperProof.Spin
attribute [local instance] matrixCStarAlgebra
namespace UnitaryProducts.PaperProof.Spin
theorem _root_.solution {ω ε : ℝ} (hs : 0 < Real.sin (ω / 2))
    (hc : 0 < Real.cos ε) :
    Real.cos (stepAngle ω ε) = Real.sin (ω / 2) * Real.cos ε /
      Real.sqrt ((Real.sin (ω / 2) * Real.cos ε) ^ 2 + Real.sin ε ^ 2) ∧
    Real.sin (stepAngle ω ε) = Real.sin ε /
      Real.sqrt ((Real.sin (ω / 2) * Real.cos ε) ^ 2 + Real.sin ε ^ 2) := by
  have hangle : stepAngle ω ε =
      Real.arctan (Real.sin ε / (Real.sin (ω / 2) * Real.cos ε)) := by
    unfold stepAngle
    rw [Real.tan_eq_sin_div_cos]
    congr 1
    ring
  rw [hangle]
  exact axis_arctan_coordinates (mul_pos hs hc) (Real.sin ε)
end UnitaryProducts.PaperProof.Spin
