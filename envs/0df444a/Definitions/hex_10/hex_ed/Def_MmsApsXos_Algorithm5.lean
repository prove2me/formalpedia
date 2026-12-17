-- Prove2me | Definitions.hex_10.hex_ed.Def_MmsApsXos_Algorithm5
-- name    : MmsApsXos_Algorithm5
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:25:33.166159+00:00
-- url     : https://prove2.me/theorems/10ed7d37-9209-524b-bb64-f43538d90159
-- title:
--   Algorithm 5: agents U3 in case 4
-- statement:
--   Algorithm 5 (p. 59), on the case-4 instance with agents $U_2$ (carrying the APS-partitions $\hat S_j$ of Claim D.2) and $U_3$ (their own APS-partitions): initially $\hat S^1_j=\hat S_j$ for $j\in U_2$, and for $i\in U_3$, $S^1_i=\emptyset$ if $\Delta_i(S_i)>D$ and $S^1_i=S_i\cap W_3$ otherwise. Then $|U_3|$ iterations of Algorithm 3's step: only agents of $U_3$ are active and picked, active agents are filtered by Algorithm 4 with parameter $C$, and every $U_2$ agent's sets lose the allocated items outright. The law of the run is built as for Algorithm 3.
--
--   **Formalization Note** $\Delta_i$ sums $\Delta(S_i,j)$ over the other agents $j\in U_3$: the paper filters dangerous bundles "only for agents from U3" (p. 58).
-- source:
--   Feige and Grinberg, On MMS, APS and XOS, arXiv:2605.08859v1, Algorithm 5, pp. 58–59

import Mathlib
import Definitions.hex_38.hex_3f.Def_MmsApsXos_Algorithm3

namespace MmsApsXos

/-!
# Algorithm 5 (agents `U3` in case 4)

Feige and Grinberg, *On MMS, APS and XOS*, arXiv:2605.08859v1, Section D.3, pp. 57–59.

**Formalization Note.**
* Agents and items keep their names in the original instance (`Fin n`, `Fin m`). The agents of
  `U2` carry the APS-partitions `Ŝ_j` of Claim D.2 and those of `U3` their own APS-partitions,
  both in the single family `lam` (the two sets of agents are disjoint).
* Initialization (lines 4–10): for `j ∈ U2`, `Ŝ^1_j = Ŝ_j`; for `i ∈ U3`, `S^1_i = ∅` if
  `∆_i(S_i) > D` and `S^1_i = S_i ∩ W3` otherwise. `∆_i` sums `∆(S_i, j)` over the other agents
  `j` of `U3`: the paper filters dangerous bundles "only for agents from U3" (p. 58).
* Iterations (lines 11–23) are those of Algorithm 3 (`engineStep`) with the active set starting
  at `U3`, Algorithm 4 with parameter `C`, and observers `U2`, whose sets lose the allocated items
  outright. The run has `|U3|` iterations; its law is `alg5Law`, a `PMF` over trajectories.
-/

open Finset

/-- Algorithm 5's initial state (lines 1–10). -/
noncomputable def alg5Init {n m : ℕ} (v : Fin n → Finset (Fin m) → ℝ)
    (lam : Fin n → Finset (Fin m) → ℝ) (U3 : Finset (Fin n)) (W3 : Finset (Fin m)) (D : ℝ) :
    AState n m :=
  { active := U3
    filt := fun i S => if i ∈ U3 then
        (if D < damageExcept v lam U3 i S then ∅ else S ∩ W3) else S
    bundle := fun _ => ∅ }

/-- The law of a run of Algorithm 5 (threshold `a`, parameters `C, D`, choices `ch`): `|U3|`
iterations of the Algorithm 3 step with observers `U2`. -/
noncomputable def alg5Law {n m : ℕ} (v : Fin n → Finset (Fin m) → ℝ)
    (lam : Fin n → Finset (Fin m) → ℝ) (U2 U3 : Finset (Fin n)) (W3 : Finset (Fin m))
    (a C D : ℝ) (ch : AChoices n m) : PMF (Fin (U3.card + 1) → AState n m) :=
  engineTraj (engineStep v lam a C U2 ch) (alg5Init v lam U3 W3 D) U3.card

end MmsApsXos


