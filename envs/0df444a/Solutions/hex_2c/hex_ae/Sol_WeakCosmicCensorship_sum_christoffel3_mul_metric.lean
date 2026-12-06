-- Prove2me | solution 1 for WeakCosmicCensorship.sum_christoffel3_mul_metric
-- status  : ACCEPTED   (prove)
-- author  : @BishopWolf
-- created : 2026-12-06T01:23:30.655807+00:00
-- url     : https://prove2.me/submissions/7519eb9a-4a1b-4634-a6c0-df5cf322a2c3

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime

open Set StrongCosmicCensorship

open WeakCosmicCensorship

/-- The metric-dual of the three-dimensional Christoffel symbol is the symbol of the first kind. -/
theorem solution (h : Field3) (x : Coords3) (hdet : IsUnit (h x).det)
    (hsym : ∀ a b : Fin 3, h x a b = h x b a) (a b c : Fin 3) :
    ∑ e : Fin 3, christoffel3 h e a b x * h x e c
      = (1 / 2 : ℝ) * (pd3 a (fun z => h z c b) x + pd3 b (fun z => h z a c) x
          - pd3 c (fun z => h z a b) x) := by
  have hbase : ∀ d c : Fin 3, (∑ e : Fin 3, ginv3 h x d e * h x e c)
      = if d = c then 1 else 0 := by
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
  have hsum : ∀ d c : Fin 3, (∑ e : Fin 3, ginv3 h x e d * h x e c)
      = if d = c then 1 else 0 := by
    intro d c
    rw [← hbase d c]
    exact Finset.sum_congr rfl fun e _ => by rw [hsym' e d]
  calc ∑ e : Fin 3, christoffel3 h e a b x * h x e c
      = ∑ e : Fin 3, ∑ d : Fin 3, ((1 / 2 : ℝ) * ginv3 h x e d *
          (pd3 a (fun z => h z d b) x + pd3 b (fun z => h z a d) x
            - pd3 d (fun z => h z a b) x)) * h x e c := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [christoffel3, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun d _ => by ring
    _ = (1 / 2 : ℝ) * ∑ e : Fin 3, ∑ d : Fin 3, ginv3 h x e d * h x e c *
          (pd3 a (fun z => h z d b) x + pd3 b (fun z => h z a d) x
            - pd3 d (fun z => h z a b) x) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun d _ => by ring
    _ = (1 / 2 : ℝ) * ∑ d : Fin 3, (∑ e : Fin 3, ginv3 h x e d * h x e c) *
          (pd3 a (fun z => h z d b) x + pd3 b (fun z => h z a d) x
            - pd3 d (fun z => h z a b) x) := by
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← Finset.sum_mul]
    _ = (1 / 2 : ℝ) * (pd3 a (fun z => h z c b) x + pd3 b (fun z => h z a c) x
          - pd3 c (fun z => h z a b) x) := by
        simp only [hsum]
        simp

