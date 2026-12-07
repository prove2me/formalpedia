-- Prove2me | solution 1 for WeakCosmicCensorship.sum_christoffel_mul_metric
-- status  : ACCEPTED   (prove)
-- author  : @BishopWolf
-- created : 2026-12-06T09:19:03.901858+00:00
-- url     : https://prove2.me/submissions/2660cfa4-9a8a-4110-8f43-96267ecc1f49

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime

open Set StrongCosmicCensorship

open WeakCosmicCensorship

/-- The metric-dual of the four-dimensional Christoffel symbol is the symbol of the first kind. -/
theorem solution (g : MetricField) (x : Coords) (hdet : IsUnit (g x).det)
    (hsym : ∀ a b : Fin 4, g x a b = g x b a) (a b c : Fin 4) :
    ∑ e : Fin 4, christoffel g e a b x * g x e c
      = (1 / 2 : ℝ) * (pd a (fun z => g z c b) x + pd b (fun z => g z a c) x
          - pd c (fun z => g z a b) x) := by
  have hginv : ∀ d e : Fin 4, ginv g x d e = ginv g x e d := by
    intro d e
    have hT : Matrix.transpose (g x) = g x := by
      ext u v
      exact hsym v u
    calc ginv g x d e = ((g x)⁻¹) d e := rfl
      _ = (Matrix.transpose (g x))⁻¹ d e := by rw [hT]
      _ = Matrix.transpose ((g x)⁻¹) d e := by rw [Matrix.transpose_nonsing_inv]
      _ = ((g x)⁻¹) e d := rfl
      _ = ginv g x e d := rfl
  have hmul : ∀ d c : Fin 4, ∑ e : Fin 4, ginv g x d e * g x e c = if d = c then 1 else 0 := by
    intro d c
    have h' := Matrix.nonsing_inv_mul (g x) hdet
    have hdc := congrFun (congrFun h' d) c
    simpa [ginv, Matrix.mul_apply, Matrix.one_apply] using hdc
  have hmul' : ∀ d c : Fin 4, ∑ e : Fin 4, ginv g x e d * g x e c = if d = c then 1 else 0 := by
    intro d c
    rw [← hmul d c]
    exact Finset.sum_congr rfl fun e _ => by rw [hginv e d]
  calc ∑ e : Fin 4, christoffel g e a b x * g x e c
      = ∑ e : Fin 4, ∑ d : Fin 4, ((1 / 2 : ℝ) * ginv g x e d *
          (pd a (fun z => g z d b) x + pd b (fun z => g z a d) x
            - pd d (fun z => g z a b) x)) * g x e c := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [christoffel, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun d _ => by ring
    _ = (1 / 2 : ℝ) * ∑ e : Fin 4, ∑ d : Fin 4, ginv g x e d * g x e c *
          (pd a (fun z => g z d b) x + pd b (fun z => g z a d) x
            - pd d (fun z => g z a b) x) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun d _ => by ring
    _ = (1 / 2 : ℝ) * ∑ d : Fin 4, (∑ e : Fin 4, ginv g x e d * g x e c) *
          (pd a (fun z => g z d b) x + pd b (fun z => g z a d) x
            - pd d (fun z => g z a b) x) := by
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← Finset.sum_mul]
    _ = (1 / 2 : ℝ) * (pd a (fun z => g z c b) x + pd b (fun z => g z a c) x
          - pd c (fun z => g z a b) x) := by
        simp only [hmul']
        simp
