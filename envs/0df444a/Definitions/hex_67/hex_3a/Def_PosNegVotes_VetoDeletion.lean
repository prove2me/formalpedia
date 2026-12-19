-- Prove2me | Definitions.hex_67.hex_3a.Def_PosNegVotes_VetoDeletion
-- name    : PosNegVotes_VetoDeletion
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-18T17:30:07.200479+00:00
-- url     : https://prove2.me/theorems/673af643-f32d-5237-a8c8-bd886596b983
-- title:
--   CVD, MVD, counterfactual stability, IMVD and the greedy veto deletion (Definitions 2, 3)
-- statement:
--   Let $R$ be a rule, $E$ an election and $T \subseteq C$.
--   - **Definition 2 (CVD).** $R$ satisfies Counterfactual Veto Deletion at $T$ if no candidate $c \notin T$ is selected by $R$ on $E_T$.
--   - **Definition 3 (MVD).** $R$ satisfies Maximal Veto Deletion at $T$ if every $c \in T \setminus R(E_T)$ is selected by $R$ on $E_{T \setminus \{c\}}$.
--   - $R$ is **counterfactually stable at $T$** if it satisfies CVD and MVD at $T$.
--   - **IMVD.** $R$ satisfies Inclusion-Maximal Veto Deletion at $T$ if for every $c \in T$ with $c \notin R(E_T)$, $R$ fails CVD at $T \setminus \{c\}$.
--   - **Greedy veto deletion.** Start with $T_0 = C$. While some $c \in T_j$ with $c \notin R(E_{T_j})$ keeps CVD at $T_j \setminus \{c\}$, delete one such $c$ (any choice). The instances queried at $T_j$ are $E_{T_j}$ and $E_{T_j \setminus \{c\}}$ for $c \in T_j$.
-- source:
--   Kraiczy, Papasotiropoulos, Pierczyński, Skowron, Proportional Committee Elections with Positive and Negative Votes, arXiv:2503.01985v2, §3.3, Definitions 2, 3, PDF pp. 13–14

import Mathlib
import Definitions.hex_c6.hex_9f.Def_PosNegVotes_Election

namespace PosNegVotes

variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]

/-- **Definition 2** (Counterfactual Veto Deletion, PDF p. 13): `R` satisfies CVD at `T` (for
`E`) if no candidate `c ∉ T` is selected under `R` on `E_T`. -/
def SatisfiesCVD (R : Rule V C) (E : Election V C) (T : Finset C) : Prop :=
  ∀ c, c ∉ T → c ∉ R (E.restrictVetoes T)

/-- **Definition 3** (Maximal Veto Deletion, PDF p. 14): `R` satisfies MVD at `T` if every
`c ∈ T ∖ R(E_T)` is winning in `E_{T ∖ {c}}`. -/
def SatisfiesMVD (R : Rule V C) (E : Election V C) (T : Finset C) : Prop :=
  ∀ c ∈ T, c ∉ R (E.restrictVetoes T) → c ∈ R (E.restrictVetoes (T.erase c))

/-- `R` is **counterfactually stable at `T`** (PDF p. 14): it satisfies CVD and MVD at `T`. -/
def CounterfactuallyStableAt (R : Rule V C) (E : Election V C) (T : Finset C) : Prop :=
  SatisfiesCVD R E T ∧ SatisfiesMVD R E T

/-- **Inclusion-Maximal Veto Deletion** (PDF p. 14): for every `c ∈ T` not selected under `E_T`,
removing `c` from `T` creates a CVD violation, i.e. `R` fails CVD at `T ∖ {c}`. -/
def SatisfiesIMVD (R : Rule V C) (E : Election V C) (T : Finset C) : Prop :=
  ∀ c ∈ T, c ∉ R (E.restrictVetoes T) → ¬ SatisfiesCVD R E (T.erase c)

/-- One step of the greedy veto deletion (PDF p. 14): the veto against `c ∈ T` may be deleted
if `c` is not selected under `E_T` and `R` still satisfies CVD at `T ∖ {c}`. -/
def GreedyRemovable (R : Rule V C) (E : Election V C) (T : Finset C) (c : C) : Prop :=
  c ∈ T ∧ c ∉ R (E.restrictVetoes T) ∧ SatisfiesCVD R E (T.erase c)

/-- A run of the **greedy algorithm** of Proposition 7 (PDF p. 14): start with `T₀ = C` (where
CVD holds vacuously); while some `c` is greedily removable from `T_j`, remove one such `c`
(any choice); stop at `T_r` when none is. -/
def IsGreedyVetoRun (R : Rule V C) (E : Election V C) (Ts : ℕ → Finset C) (r : ℕ) : Prop :=
  Ts 0 = Finset.univ ∧
  (∀ j < r, ∃ c, GreedyRemovable R E (Ts j) c ∧ Ts (j + 1) = (Ts j).erase c) ∧
  ¬ ∃ c, GreedyRemovable R E (Ts r) c

/-- The veto sets `T'` on which a greedy run queries the rule: for each visited `T_j`
(`j ⩽ r`), the instance `E_{T_j}` and the instances `E_{T_j ∖ {c}}`, `c ∈ T_j`. Each query is one
evaluation of `R` on an election `E_{T'}` (same candidates, voters, `k` and approvals;
disapprovals restricted to `T'`). -/
def greedyQueries (Ts : ℕ → Finset C) (r : ℕ) : Finset (Finset C) :=
  (Finset.range (r + 1)).biUnion fun j => insert (Ts j) ((Ts j).image fun c => (Ts j).erase c)

end PosNegVotes


