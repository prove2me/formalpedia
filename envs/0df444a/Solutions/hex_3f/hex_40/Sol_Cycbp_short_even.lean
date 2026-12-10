-- Prove2me | solution 1 for Cycbp.short_even
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T23:05:07.190131+00:00
-- url     : https://prove2.me/submissions/8546c6fa-5670-4eec-9384-39cf25ea691c

import Definitions.hex_fc.hex_47.Def_Cycbp_Far
import Theorems.hex_9b.hex_65.Thm_Cycbp_path_up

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

theorem PP2_of_kpath {k n : ℕ} {x y : Fin n} (hxy : x ≠ y) (h : HasKPath (PP k n 1) k x y) :
    (PP k n 2).Adj x y := by
  rw [PP, proc_succ]
  exact Or.inr ⟨hxy, h⟩

end Cycbp

open Cycbp
open SimpleGraph
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
universe u
variable {V : Type u} {k : ℕ}

/-- **(b)** `d` even, `k + 1 ≤ d ≤ 2k - 4`: the ends of `P_{d+1}` are adjacent in round 2 (case
`(S_{≥2})` of the round-2 lemma, `s = 2`). -/
theorem solution (hk5 : 5 ≤ k) (hko : k % 2 = 1) {d : ℕ} (hd0 : k + 1 ≤ d) (hd1 : d + 4 ≤ 2 * k)
    (he : d % 2 = 0) : (PP k (d + 1) 2).Adj ⟨0, by omega⟩ ⟨d, by omega⟩ :=
  PP2_of_kpath (fun e => by have := congrArg Fin.val e; simp at this; omega)
    (path_up hk5 (s := 2) (p := (d - k - 1) / 2) (q := (3 * k - 5 - d) / 2) (by norm_num) (by omega)
      (by simp only; omega) (by simp only; omega))
