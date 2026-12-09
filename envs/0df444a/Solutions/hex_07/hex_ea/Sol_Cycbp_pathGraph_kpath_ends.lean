-- Prove2me | solution 1 for Cycbp.pathGraph_kpath_ends
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:58:01.680403+00:00
-- url     : https://prove2.me/submissions/106af49e-29ab-486a-aed0-f39fd4c61af0

import Definitions.hex_e0.hex_f0.Def_Cycbp_PathRound

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u} {G : SimpleGraph V}

theorem HasKPath.exists_isPathFn {k : ℕ} {x y : V} (h : HasKPath G k x y) :
    ∃ f : ℕ → V, IsPathFn G k f x y := by
  obtain ⟨p, hp, hl⟩ := h
  refine ⟨fun i => p.getVert i, ⟨by omega, p.getVert_zero, ?_, ?_, ?_⟩⟩
  · rw [show k - 1 = p.length by omega]
    exact p.getVert_length
  · intro i hi
    exact p.adj_getVert_succ (by omega)
  · intro i j hi hj e
    rw [p.getVert_eq_support_getElem (by omega), p.getVert_eq_support_getElem (by omega)] at e
    exact (hp.support_nodup.getElem_inj_iff).mp e

end Cycbp

open Cycbp
open SimpleGraph

/-- A `k`-path of `P_n` runs straight along the path: its ends differ by `k − 1`. -/
theorem solution {k n : ℕ} (hk : 2 ≤ k) {x y : Fin n}
    (h : HasKPath (pathGraph n) k x y) :
    y.val = x.val + (k - 1) ∨ x.val = y.val + (k - 1) := by
  obtain ⟨f, hf⟩ := h.exists_isPathFn
  have step : ∀ t, t + 1 < k →
      (f (t + 1)).val = (f t).val + 1 ∨ (f t).val = (f (t + 1)).val + 1 := fun t ht => by
    have := hf.adj t ht
    rw [pathGraph_adj] at this
    omega
  have noback : ∀ t, t + 2 < k → (f (t + 2)).val ≠ (f t).val := fun t ht e => by
    have := hf.inj (t + 2) t (by omega) (by omega) (Fin.ext e)
    omega
  have hx := hf.start
  have hy := hf.stop
  rcases step 0 (by omega) with h0 | h0
  · left
    have key : ∀ t, t < k → (f t).val = (f 0).val + t := by
      intro t
      induction t using Nat.strong_induction_on with
      | _ t ih =>
        intro ht
        rcases (by omega : t = 0 ∨ t = 1 ∨ 2 ≤ t) with rfl | rfl | h2
        · rfl
        · simpa using h0
        · have a := ih (t - 1) (by omega) (by omega)
          have b := ih (t - 2) (by omega) (by omega)
          have s := step (t - 1) (by omega)
          have nb := noback (t - 2) (by omega)
          rw [show t - 1 + 1 = t by omega] at s
          rw [show t - 2 + 2 = t by omega] at nb
          omega
    rw [← hx, ← hy, key (k - 1) (by omega)]
  · right
    have key : ∀ t, t < k → (f t).val + t = (f 0).val := by
      intro t
      induction t using Nat.strong_induction_on with
      | _ t ih =>
        intro ht
        rcases (by omega : t = 0 ∨ t = 1 ∨ 2 ≤ t) with rfl | rfl | h2
        · rfl
        · simpa using h0.symm
        · have a := ih (t - 1) (by omega) (by omega)
          have b := ih (t - 2) (by omega) (by omega)
          have s := step (t - 1) (by omega)
          have nb := noback (t - 2) (by omega)
          rw [show t - 1 + 1 = t by omega] at s
          rw [show t - 2 + 2 = t by omega] at nb
          omega
    have := key (k - 1) (by omega)
    rw [hx, hy] at this
    omega
