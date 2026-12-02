-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.involution_distance
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:23:33.001934+00:00
-- url     : https://prove2.me/submissions/b55dccb3-2716-45b4-977f-7d988562ce4e

module
public import Definitions.hex_fd.hex_bb.Def_UnitaryProducts_PaperProof_UnitExamples
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_7b.hex_fe.Def_UnitaryProducts_PaperProof_OddResonance
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
public import Theorems.hex_4d.hex_47.Thm_UnitaryProducts_PaperProof_Spin_spin_distance

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Real Set Matrix Filter MeasureTheory Asymptotics
open UnitaryProducts UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof UnitaryProducts.PaperProof.Spin
attribute [local instance] matrixCStarAlgebra
namespace UnitaryProducts.PaperProof.Spin
theorem _root_.solution {d : ℕ} [NeZero d]
    {N : Matrix (Fin d) (Fin d) ℂ} (hN : N.IsHermitian) (hNN : N * N = 1)
    (a b : ℝ) : ‖evol N a - evol N b‖ = 2 * |Real.sin ((a - b) / 2)| := by
  have hanti : N * N + N * N = (2 * Real.cos (0 : ℝ) : ℂ) • 1 := by
    rw [hNN, Real.cos_zero]
    module
  have he := spin_distance hN hN hNN hNN 0 hanti a b
  rw [Real.cos_zero, mul_one] at he
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [he, mul_pow, sq_abs]
  have hc := Real.cos_sub a b
  have hh := Real.cos_two_mul ((a - b) / 2)
  rw [show 2 * ((a - b) / 2) = a - b by ring] at hh
  have ht := Real.cos_sq_add_sin_sq ((a - b) / 2)
  linear_combination 2 * hc - 2 * hh - 4 * ht
end UnitaryProducts.PaperProof.Spin
