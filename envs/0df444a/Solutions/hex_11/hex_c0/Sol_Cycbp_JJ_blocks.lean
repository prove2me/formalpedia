-- Prove2me | solution 1 for Cycbp.JJ_blocks
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T07:13:24.315251+00:00
-- url     : https://prove2.me/submissions/977269ad-188d-4cf1-9dfd-dc4c48a287b5

import Definitions.hex_88.hex_46.Def_Cycbp_ChordBase
import Theorems.hex_68.hex_7a.Thm_Cycbp_step_adj_blocks

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem proc_succ (k : ℕ) (G : SimpleGraph V) (i : ℕ) :
    proc k G (i + 1) = step k (proc k G i) :=
  Function.iterate_succ_apply' _ _ _

theorem le_step (k : ℕ) (G : SimpleGraph V) : G ≤ step k G :=
  fun _ _ h => Or.inl h

theorem proc_mono (k : ℕ) (G : SimpleGraph V) : Monotone (proc k G) :=
  monotone_nat_of_le_succ fun i => by rw [proc_succ]; exact le_step k _

end Cycbp

namespace Cycbp

set_option linter.unusedSimpArgs false

open SimpleGraph

universe u

section Mono

variable {V : Type u}

theorem le_proc (k : ℕ) (G : SimpleGraph V) (i : ℕ) : G ≤ proc k G i :=
  proc_mono k G (Nat.zero_le i)

end Mono

section Coord

variable {k : ℕ}

theorem cv_eq_iff (hk : 0 < k) {x y : ℤ} : cv hk x = cv hk y ↔ x % k = y % k := by
  rw [Fin.ext_iff, ← cv_val hk x, ← cv_val hk y]
  omega

theorem cv_add_k (hk : 0 < k) (x : ℤ) : cv hk (x + k) = cv hk x := by
  rw [cv_eq_iff, Int.add_emod_right]

/-- Two representatives `x = y + k` name the same vertex. -/
theorem cv_congr (hk : 0 < k) {x y : ℤ} (h : x = y + k) : cv hk x = cv hk y := by
  rw [h, cv_add_k]

end Coord

namespace Blk

end Blk

section J

variable {k : ℕ}

theorem cv_ne_succ (hk2 : 2 ≤ k) (x : ℤ) : cv (k := k) (by omega) x ≠ cv (k := k) (by omega) (x + 1) := by
  intro h
  have h' := (cv_eq_iff (by omega)).mp h
  have := Int.emod_emod_of_dvd x (dvd_refl (k : ℤ))
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, show x - (x + 1) = -1 by ring] at h'
  have h2 : (-1 : ℤ) % k = k - 1 := by
    rw [show (-1 : ℤ) = (k - 1) + k * (-1) by ring, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  rw [h2] at h'
  omega

theorem Jg_cyc (hk2 : 2 ≤ k) (j : ℕ) (x : ℤ) :
    (Jg k j).Adj (cv (by omega) x) (cv (by omega) (x + 1)) := by
  refine ⟨cv_ne_succ hk2 x, Or.inl ?_⟩
  rw [cv_val, cv_val, ← Int.sub_emod, show x + 1 - x = 1 by ring]
  exact Int.emod_eq_of_lt (by omega) (by omega)

theorem JJ_cyc (hk2 : 2 ≤ k) (j i : ℕ) (x : ℤ) :
    (JJ k j i).Adj (cv (by omega) x) (cv (by omega) (x + 1)) :=
  le_proc k _ i (Jg_cyc hk2 j x)

/-- An edge of `J_i` for which a certificate exists in `J_i` is an edge of `J_{i+1}`. -/
theorem JJ_succ {j i : ℕ} {a b : Fin k} (h : (step k (JJ k j i)).Adj a b) : (JJ k j (i + 1)).Adj a b := by
  rw [JJ, proc_succ]; exact h

end J

end Cycbp

open Cycbp
set_option linter.unusedSimpArgs false
open SimpleGraph
universe u
variable {k : ℕ}

/-- A certificate (list of blocks) in `J_i` for the pair `c_x c_y`, with `x`, `y` given up to `± k`. -/
theorem solution (hk2 : 2 ≤ k) {j i : ℕ} (b : Blk) (bs : List Blk) (lo : ℤ) (x y : ℤ)
    (hlen : ∀ c ∈ b :: bs, 1 ≤ c.len) (htot : btot (b :: bs) = k)
    (hwin : ∀ c ∈ b :: bs, lo ≤ c.lo ∧ c.hi < lo + k)
    (hdisj : (b :: bs).Pairwise Disj)
    (hjump : (b :: bs).IsChain (fun c c' => (JJ k j i).Adj (cv (by omega) c.last) (cv (by omega) c'.s)))
    (hx : x = b.s ∨ x + k = b.s ∨ x = b.s + k)
    (hy : y = blast (b :: bs) ∨ y + k = blast (b :: bs) ∨ y = blast (b :: bs) + k) :
    (JJ k j (i + 1)).Adj (cv (by omega) x) (cv (by omega) y) := by
  have hk : 0 < k := by omega
  have h := step_adj_blocks hk hk2 (JJ_cyc hk2 j i) b bs lo hlen htot hwin hdisj hjump
  have ex : cv hk x = cv hk b.s := by
    rcases hx with e | e | e
    · rw [e]
    · exact (cv_congr hk e.symm).symm
    · exact cv_congr hk e
  have ey : cv hk y = cv hk (blast (b :: bs)) := by
    rcases hy with e | e | e
    · rw [e]
    · exact (cv_congr hk e.symm).symm
    · exact cv_congr hk e
  rw [ex, ey]
  exact JJ_succ h
