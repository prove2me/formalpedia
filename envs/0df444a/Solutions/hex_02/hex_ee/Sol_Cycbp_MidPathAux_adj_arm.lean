-- Prove2me | solution 1 for Cycbp.MidPathAux.adj_arm
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T07:45:35.771611+00:00
-- url     : https://prove2.me/submissions/85d2524f-31b0-4448-9c92-fd0fc71e0fe7

import Definitions.hex_64.hex_f2.Def_FMS1_Even_Upper_NonBip_MidPath
import Theorems.hex_b4.hex_39.Thm_Cycbp_adj_skip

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

namespace Blk

end Blk

end Cycbp

namespace Cycbp

universe u

variable {V : Type u}

/-- The left arm `u 0 … u c` is injective. -/
theorem FoldWalk.ne_left {G : SimpleGraph V} {u : ℕ → V} {L c : ℕ} (h : FoldWalk G u L c) {p q : ℕ}
    (hpq : p < q) (hq : q ≤ c) (hqL : q ≤ L) : u p ≠ u q := fun e => by
  have := h.sym p q hpq hqL e
  omega

/-- The right arm `u (c+1) … u L` is injective. -/
theorem FoldWalk.ne_right {G : SimpleGraph V} {u : ℕ → V} {L c : ℕ} (h : FoldWalk G u L c) {p q : ℕ}
    (hp : c + 1 ≤ p) (hpq : p < q) (hq : q ≤ L) : u p ≠ u q := fun e => by
  have := h.sym p q hpq hq e
  omega

end Cycbp

namespace Cycbp.MidPathAux
end Cycbp.MidPathAux
open Cycbp Cycbp.MidPathAux
universe u
variable {V : Type u} {G : SimpleGraph V}

/-- One step (of length `1` or `b`) along an arm is an edge of `G_1`. -/
theorem solution {k b : ℕ} (hk : 3 ≤ k) (hb : k - 1 = b) {u : ℕ → V} {L c : ℕ}
    (hf : FoldWalk G u L c) {p d : ℕ} (hd : d = 1 ∨ d = b) (hpL : p + d ≤ L)
    (harm : p + d ≤ c ∨ c + 1 ≤ p) : (proc k G 1).Adj (u p) (u (p + d)) := by
  rcases hd with rfl | rfl
  · exact le_proc k G 1 (hf.walk p (by omega))
  · have h := adj_skip (G := G) hk 1 (u := u) (p := p)
      (fun t ht => by rw [pow_one, hb] at ht; exact hf.walk (p + t) (by omega))
      (fun s t hs ht e => by
        rw [pow_one, hb] at hs ht
        by_contra hst
        rcases Nat.lt_or_gt_of_ne hst with h1 | h1
        · rcases harm with h2 | h2
          · exact hf.ne_left (p := p + s) (q := p + t) (by omega) (by omega) (by omega) e
          · exact hf.ne_right (p := p + s) (q := p + t) (by omega) (by omega) (by omega) e
        · rcases harm with h2 | h2
          · exact hf.ne_left (p := p + t) (q := p + s) (by omega) (by omega) (by omega) e.symm
          · exact hf.ne_right (p := p + t) (q := p + s) (by omega) (by omega) (by omega) e.symm)
    rwa [pow_one, hb] at h
