-- Prove2me | solution 1 for Cycbp.pd_round1
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:29:28.336761+00:00
-- url     : https://prove2.me/submissions/abb88a12-e8d1-426a-af6c-2fcafb74772c

import Definitions.hex_07.hex_0e.Def_Cycbp_PathFn
import Definitions.hex_c7.hex_56.Def_FMS1_Even_Lower_PD
import Theorems.hex_41.hex_9e.Thm_Cycbp_pd_kpath_ends

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

@[simp] theorem proc_zero (k : ℕ) (G : SimpleGraph V) : proc k G 0 = G := rfl

theorem proc_succ (k : ℕ) (G : SimpleGraph V) (i : ℕ) :
    proc k G (i + 1) = step k (proc k G i) :=
  Function.iterate_succ_apply' _ _ _

end Cycbp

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

namespace Cycbp

theorem pidx_spec' (ℓ : ℕ) (x : Fin (ℓ + 3)) :
    (x.val ≤ ℓ ∧ pidx ℓ x = x.val) ∨ (x.val = ℓ + 1 ∧ pidx ℓ x = 0) ∨
      (x.val = ℓ + 2 ∧ pidx ℓ x = ℓ) := by
  have := x.isLt
  unfold pidx; split_ifs <;> omega

end Cycbp

open Cycbp

theorem solution {k ℓ : ℕ} (hk : 4 ≤ k) (hℓ : k - 1 ≤ ℓ) {x y : Fin (ℓ + 3)}
    (h : (proc k (PD ℓ) 1).Adj x y) :
    (pidx ℓ x + 1 = pidx ℓ y ∨ pidx ℓ y + 1 = pidx ℓ x ∨
      pidx ℓ x + (k - 1) = pidx ℓ y ∨ pidx ℓ y + (k - 1) = pidx ℓ x) ∨
    ((x.val = 0 ∨ x.val = ℓ + 1 ∨ x.val = k - 2) ∧
      (y.val = 0 ∨ y.val = ℓ + 1 ∨ y.val = k - 2)) := by
  rw [proc_succ, proc_zero] at h
  rcases h with h | ⟨-, hp⟩
  · obtain ⟨-, h⟩ := h
    have := pidx_spec' ℓ x
    have := pidx_spec' ℓ y
    by_cases h0 : pidx ℓ x = 0 ∧ pidx ℓ y = 0
    · right; omega
    · left; omega
  · obtain ⟨f, hf⟩ := hp.exists_isPathFn
    rcases pd_kpath_ends hk hℓ hf with h | h
    · left; omega
    · right; exact h
