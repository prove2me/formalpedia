-- Prove2me | solution 1 for Cycbp.signed_diff
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:58:57.465875+00:00
-- url     : https://prove2.me/submissions/f5467ec7-8d77-4bd3-a234-7098b1ddc199

import Definitions.hex_e0.hex_f0.Def_Cycbp_PathRound
import Theorems.hex_7a.hex_5e.Thm_Cycbp_PP1_adj

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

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

theorem InSig.zero (k : ℕ) : InSig k 0 := ⟨0, 0, by simp⟩

theorem InSig.add {k : ℕ} {X Y : ℤ} (hX : InSig k X) (hY : InSig k Y) : InSig k (X + Y) := by
  obtain ⟨a, b, rfl⟩ := hX
  obtain ⟨c, d, rfl⟩ := hY
  exact ⟨a + c, b + d, by push_cast; ring⟩

/-- A finite sum of elements of Σ lies in Σ. -/
theorem InSig.sum {k : ℕ} (g : ℕ → ℤ) : ∀ m, (∀ t, t < m → InSig k (g t)) →
    InSig k (∑ t ∈ Finset.range m, g t)
  | 0, _ => by simpa using InSig.zero k
  | m + 1, h => by
    rw [Finset.sum_range_succ]
    exact (InSig.sum g m (fun t ht => h t (by omega))).add (h m (by omega))

end Cycbp

open Cycbp
open SimpleGraph

/-- **Lemma "differences, both orientations".** If `xy` is an edge of `P_n^i` with `i ≥ 1`, then
`b^i − (y − x) ∈ Σ` (as integers; `x`, `y` in either order). -/
theorem solution {k n : ℕ} (hk5 : 5 ≤ k) :
    ∀ i, 1 ≤ i → ∀ x y : Fin n, (PP k n i).Adj x y →
      InSig k (((k : ℤ) - 1) ^ i - ((y.val : ℤ) - x.val)) := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base =>
    intro x y h
    rw [PP1_adj (by omega)] at h
    rw [pow_one]
    rcases h with h | h | h | h
    · exact ⟨1, 0, by push_cast; omega⟩
    · exact ⟨0, 1, by push_cast; omega⟩
    · exact ⟨0, 0, by push_cast; omega⟩
    · exact ⟨1, 1, by push_cast; omega⟩
  | succ i hi ih =>
    intro x y h
    have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by push_cast [show 1 ≤ k by omega]; ring
    rw [PP, proc_succ] at h
    rcases h with h | ⟨-, hp⟩
    · -- an old edge: b^{i+1} − d = b^i (k−2) + (b^i − d)
      obtain ⟨α, β, hαβ⟩ := ih x y h
      refine ⟨α + (k - 1) ^ i, β, ?_⟩
      push_cast [hk1]
      linear_combination hαβ
    · -- a new edge: y − x is the sum of the b steps of a k-path of P_n^i
      obtain ⟨f, hf⟩ := hp.exists_isPathFn
      have hsum : ((y.val : ℤ) - x.val) =
          ∑ t ∈ Finset.range (k - 1), (((f (t + 1)).val : ℤ) - (f t).val) := by
        rw [Finset.sum_range_sub (fun t => ((f t).val : ℤ)), hf.stop, hf.start]
      have hpow : ((k : ℤ) - 1) ^ (i + 1) =
          ∑ _t ∈ Finset.range (k - 1), ((k : ℤ) - 1) ^ i := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hk1, pow_succ]
        ring
      rw [hsum, hpow, ← Finset.sum_sub_distrib]
      exact InSig.sum _ _ (fun t ht => ih (f t) (f (t + 1)) (hf.adj t (by omega)))
