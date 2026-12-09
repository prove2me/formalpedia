-- Prove2me | solution 1 for Cycbp.lol_forced
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:06:55.29499+00:00
-- url     : https://prove2.me/submissions/327f4fca-579b-42d5-b592-45e8bd86faf0

import Definitions.hex_e6.hex_c7.Def_Cycbp_LemmaC
import Theorems.hex_d9.hex_7b.Thm_Cycbp_IsPathFn_interior

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem lollipop_adj {k : ℕ} {x y : Fin k} :
    (lollipop k).Adj x y ↔
      (x.val + 1 = y.val ∨ y.val + 1 = x.val ∨ (x.val = 0 ∧ y.val = 2) ∨ (x.val = 2 ∧ y.val = 0)) :=
  Iff.rfl

theorem lollipop_mid {k : ℕ} (v : Fin k) (h3 : 3 ≤ v.val) (_h : v.val + 2 ≤ k) :
    Mid (lollipop k) v := by
  intro w
  rw [lollipop_adj]
  omega

end Cycbp

open Cycbp
open SimpleGraph
universe u
variable {V : Type u}

/-- In `L_k`, a `k`-path starting at `p_k` runs `p_k, p_{k-1}, …, p_3`. -/
theorem solution {k : ℕ} (hk : 5 ≤ k) {f : ℕ → Fin k} {z y : Fin k}
    (hf : IsPathFn (lollipop k) k f z y) (hz : z.val = k - 1) :
    ∀ t, t + 3 ≤ k → (f t).val = k - 1 - t := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ht
    rcases Nat.lt_or_ge t 2 with h2 | h2
    · rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
      · rw [hf.start, hz, Nat.sub_zero]
      · have := hf.adj 0 (by omega)
        rw [hf.start, Nat.zero_add, lollipop_adj] at this
        omega
    · -- f (t-1) has value k - t ∈ [3, k-2]; its path-neighbours are f (t-2) (value k-t+1) and f t
      have h1 := ih (t - 1) (by omega) (by omega)
      have h2' := ih (t - 2) (by omega) (by omega)
      have hmid := lollipop_mid (f (t - 1)) (by omega) (by omega)
      have hi := hf.interior (i := t - 1) (by omega) (by omega)
        (a := ⟨k - t + 1, by omega⟩) (b := ⟨k - t - 1, by omega⟩) (fun w hw => by
          rw [hmid w] at hw
          rcases hw with hw | hw
          · right; ext; simp only; omega
          · left; ext; simp only; omega)
      rw [show t - 1 - 1 = t - 2 by omega, show t - 1 + 1 = t by omega] at hi
      rcases hi with ⟨-, e⟩ | ⟨e, -⟩
      · rw [e]; simp only; omega
      · have := congrArg Fin.val e; simp only at this; omega
