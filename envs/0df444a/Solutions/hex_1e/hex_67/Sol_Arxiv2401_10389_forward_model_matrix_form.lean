-- Prove2me | solution 1 for Arxiv2401_10389.forward_model_matrix_form
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-27T09:21:07.031489+00:00
-- url     : https://prove2.me/submissions/c9bb1c1b-25b3-44d9-8b3c-6558f3d6604e

import Mathlib
import Definitions.hex_e4.hex_4c.Def_Arxiv2401_10389_Basic

open Matrix Filter Topology Asymptotics
open Arxiv2401_10389
theorem solution {Ne Ns : ℕ} (R : Matrix (Fin Ne) (Fin Ns) ℂ) (γ : Fin Ns → ℂ)
    (T : Matrix (Fin Ne) (Fin Ns) ℂ) (u : Fin Ne → ℂ) :
    aberratedSignal R γ T u = forwardModel R γ T u := by
  have h : ∀ m n, transferMatrix R γ T m n = ∑ s, R m s * γ s * T n s := by
    intro m n
    simp only [transferMatrix, Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    simp [Matrix.diagonal_apply]
  funext m
  simp only [aberratedSignal, forwardModel, Matrix.mulVec, dotProduct, h, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun n _ => Finset.sum_congr rfl (fun s _ => ?_))
  ring


