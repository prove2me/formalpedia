-- Prove2me | Definitions.hex_0d.hex_19.Def_OnlineSelfishLB_Unrelated
-- name    : OnlineSelfishLB_Unrelated
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:38:34.252483+00:00
-- url     : https://prove2.me/theorems/0d193ca3-7107-5b7c-9214-56c8c1e6fcca
-- title:
--   Algorithm 2: the online Nisan–Ronen mechanism on unrelated machines
-- statement:
--   On unrelated machines each machine $i$ reports a processing time $d_{ij}$ when job $j$ arrives. **Algorithm 2** assigns job $j$ to a machine with the shortest reported time (ties to the smallest index) and pays it the second-shortest reported time (the least reported time among the other machines); the other machines receive nothing for $j$. Machine $i$'s total payment is the sum over its jobs.
--
--   **Formalization Note** Uses the published `AlgMechDesign.MinWork` vocabulary (declaration matrices, allocations `Fin k → Fin m`). Job $j$'s machine and payment depend only on the reports at its arrival. The second-shortest time needs $m\ge2$ (it is $0$ when there is no other machine; Theorem 3 assumes $m\ge2$).
-- source:
--   Wang, Xu and Zhang, Online Selfish Load Balancing, arXiv:2412.20711v3, Algorithm 2 and Appendix A, p. 22

import Mathlib
import Definitions.hex_15.hex_54.Def_AlgMechDesign_MinWork_Model

namespace OnlineSelfishLB

/-!
# Algorithm 2: the online Nisan–Ronen mechanism on unrelated machines

Wang, Xu and Zhang, *Online Selfish Load Balancing*, arXiv:2412.20711v3, Algorithm 2 and
Appendix A, p. 22.

**Formalization Note.**
* The model is the published `AlgMechDesign.MinWork` vocabulary (Nisan–Ronen task scheduling):
  machines (agents) `Fin m`, jobs (tasks) `Fin k`, a declaration matrix `d i j` (machine `i`'s
  reported processing time of job `j`), allocations `Fin k → Fin m`, load, makespan, quasi-linear
  utility `payment − true time of the assigned jobs` and `IsTruthful` (for every positive
  declaration of the others, declaring the true times is best). Times are positive, as there.
* Online reporting: machine `i` reports `d i j` on the arrival of job `j`. Algorithm 2 treats each
  job alone: job `j`'s machine and payment depend only on column `j` of the declarations, i.e. on
  the reports made at its arrival. With the others' declarations fixed, an adaptive reporting
  strategy of machine `i` produces one row of declarations, so `IsTruthful` over all rows is
  truthfulness for machines that report online.
* `alg2Winner d j` is a machine with the shortest reported time for job `j`, ties broken towards
  the smallest index (any fixed rule; the paper leaves ties open). `alg2Price d j` is the
  second-shortest reported time: the least reported time among the other machines, which needs
  `m ≥ 2` (Algorithm 2, line 2); it is `0` when there is no other machine. The winner of job `j`
  is paid `alg2Price d j` for it; the others get nothing for it (line 3).
-/

open Finset

/-- The machine Algorithm 2 assigns job `j` to: the smallest index among the machines with the
shortest reported time `d i j` (line 2). -/
noncomputable def alg2Winner {m k : ℕ} [NeZero m] (d : Fin m → Fin k → ℝ) (j : Fin k) : Fin m := by
  classical
  exact (univ.filter (fun i => ∀ i', d i j ≤ d i' j)).min'
    (by
      obtain ⟨i, -, hi⟩ := Finset.exists_min_image univ (fun i => d i j) univ_nonempty
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i' => hi i' (Finset.mem_univ _)⟩⟩)

/-- The second-shortest reported time for job `j`: the least `d i j` over the machines other than
the winner (line 2); `0` if there is no other machine. -/
noncomputable def alg2Price {m k : ℕ} [NeZero m] (d : Fin m → Fin k → ℝ) (j : Fin k) : ℝ := by
  classical
  exact if h : (univ.erase (alg2Winner d j)).Nonempty then
    (univ.erase (alg2Winner d j)).inf' h (fun i => d i j) else 0

/-- Algorithm 2's allocation rule: job `j` goes to `alg2Winner d j` (line 3). -/
noncomputable def alg2Alloc {m k : ℕ} [NeZero m] (d : Fin m → Fin k → ℝ) : Fin k → Fin m :=
  fun j => alg2Winner d j

/-- Algorithm 2's payments: machine `i` receives the second-shortest reported time of every job it
is assigned (line 3), `P_i = ∑_{j : x_ij = 1} P_ij`. -/
noncomputable def alg2Pay {m k : ℕ} [NeZero m] (d : Fin m → Fin k → ℝ) (i : Fin m) : ℝ := by
  classical
  exact ∑ j ∈ univ.filter (fun j => alg2Winner d j = i), alg2Price d j

end OnlineSelfishLB


