-- Prove2me | solution 1 for WeakCosmicCensorship.scalar_contraction_lowered3
-- status  : ACCEPTED   (prove)
-- author  : @BishopWolf
-- created : 2026-12-06T01:20:34.379037+00:00
-- url     : https://prove2.me/submissions/897be51c-ae90-4552-b5db-8e2b40d26af8

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime

open Set StrongCosmicCensorship
open WeakCosmicCensorship

/-- The double contraction of the lowered three-dimensional Riemann tensor with the inverse metric
is the scalar curvature. -/
theorem solution (h : Field3) (x : Coords3)
    (hdet : IsUnit (h x).det) (hsym : ∀ a b : Fin 3, h x a b = h x b a) :
    (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
        ginv3 h x a c * ginv3 h x b d * (∑ e : Fin 3, h x a e * riemann3 h e b c d x))
      = scalarCurvature3 h x := by
  have hbase : ∀ d c : Fin 3, (∑ e : Fin 3, ginv3 h x d e * h x e c) = if d = c then 1 else 0 := by
    intro d c
    have h' := Matrix.nonsing_inv_mul (h x) hdet
    have hdc := congrFun (congrFun h' d) c
    simpa [ginv3, Matrix.mul_apply, Matrix.one_apply] using hdc
  have hsym' : ∀ d e : Fin 3, ginv3 h x d e = ginv3 h x e d := by
    intro d e
    have hT : Matrix.transpose (h x) = h x := by
      ext u v
      exact hsym v u
    calc ginv3 h x d e = ((h x)⁻¹) d e := rfl
      _ = (Matrix.transpose (h x))⁻¹ d e := by rw [hT]
      _ = Matrix.transpose ((h x)⁻¹) d e := by rw [Matrix.transpose_nonsing_inv]
      _ = ((h x)⁻¹) e d := rfl
      _ = ginv3 h x e d := rfl
  have hdelta : ∀ c e : Fin 3, (∑ a : Fin 3, ginv3 h x a c * h x a e) = if c = e then 1 else 0 := by
    intro c e
    rw [← hbase c e]
    exact Finset.sum_congr rfl fun a _ => by rw [hsym' a c]
  simp only [scalarCurvature3, ricci3, Finset.mul_sum]
  -- reorder the fivefold sum so that the a-sum is innermost
  have step1 : (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3, ∑ e : Fin 3,
      (ginv3 h x a c * ginv3 h x b d) * (h x a e * riemann3 h e b c d x))
      = ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3, ∑ e : Fin 3, ∑ a : Fin 3,
      (ginv3 h x a c * ginv3 h x b d) * (h x a e * riemann3 h e b c d x) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_comm]
  rw [step1]
  have step2 : (∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3, ∑ e : Fin 3, ∑ a : Fin 3,
      (ginv3 h x a c * ginv3 h x b d) * (h x a e * riemann3 h e b c d x))
      = ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3, ∑ e : Fin 3,
      (if c = e then 1 else 0) * (ginv3 h x b d * riemann3 h e b c d x) := by
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => ?_
    calc ∑ a : Fin 3, (ginv3 h x a c * ginv3 h x b d) * (h x a e * riemann3 h e b c d x)
        = ∑ a : Fin 3, (ginv3 h x a c * h x a e) * (ginv3 h x b d * riemann3 h e b c d x) :=
          Finset.sum_congr rfl fun a _ => by ring
      _ = (∑ a : Fin 3, ginv3 h x a c * h x a e) * (ginv3 h x b d * riemann3 h e b c d x) :=
          (Finset.sum_mul ..).symm
      _ = (if c = e then 1 else 0) * (ginv3 h x b d * riemann3 h e b c d x) := by
          rw [hdelta c e]
  rw [step2]
  have step3 : (∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3, ∑ e : Fin 3,
      (if c = e then 1 else 0) * (ginv3 h x b d * riemann3 h e b c d x))
      = ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
      ginv3 h x b d * riemann3 h c b c d x := by
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun d _ => ?_
    have h1 : ∀ e : Fin 3, (if c = e then (1 : ℝ) else 0) *
        (ginv3 h x b d * riemann3 h e b c d x)
        = if e = c then ginv3 h x b d * riemann3 h e b c d x else 0 := by
      intro e
      by_cases hce : c = e
      · subst hce
        simp
      · have hce' : ¬ e = c := fun hh => hce hh.symm
        simp [hce, hce']
    simp only [h1]
    rw [Finset.sum_ite_eq']
    simp
  rw [step3]
  -- match the two sides
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]

