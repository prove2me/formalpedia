-- Prove2me | Definitions.hex_53.hex_fd.Def_BlackBoxContracts_Instances
-- name    : BlackBoxContracts_Instances
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:36:27.956613+00:00
-- url     : https://prove2.me/theorems/53fd9909-eeee-5c98-b421-86f5c293b1a2
-- title:
--   The explicit instances of Table 2 (Prop. 4.1), Table 5 (Prop. 5.4), Proposition 6.1 and Example A.1
-- statement:
--   * Table 2 (p. 19), agents $\{x,y\}\cup[2n]$ with one action each: with $k=|S\cap\{x,y\}|$, $i=|S\cap[2n]|$, $f(S)=0,4,5$ ($i=0$), $2,4,5$ plus $i/\sqrt n$ ($0<i<2n-1$), $2,5,5$ (if $[n]\subseteq S$) or $3,4,6$ (otherwise) plus $(2n-1)/\sqrt n$ ($i=2n-1$), $4,6,7$ plus $(2n-1)/\sqrt n$ ($i=2n$), for $k=0,1,2$; costs $c_x=c_y=0$, $c_i=2/(3n)$; the contract of Claim 4.4 ($0$ for $x,y$, $4/(9n)$ otherwise).
--   * Table 5 (p. 23): $A_1=\{1,2\}$, $A_2=\{3\}$, $f=0,0,1,0,5.5,1,1,10$ on $\emptyset,\{1\},\{2\},\{3\},\{1,2\},\{1,3\},\{2,3\},\{1,2,3\}$, costs $0.75, 8.5, 0.25$.
--   * Proposition 6.1 (p. 24): four agents, the monotone closure of $f(\{1,2\})=2$, $f(\{1,3\})=f(\{2,4\})=1$, $f(\{1,2,3\})=f(\{1,2,4\})=\phi+1$, costs $1,1,0,0$.
--   * Example A.1 (p. 26): two agents, $f(\emptyset)=0$, $f(\{1\})=f(\{2\})=180$, $f(\{1,2\})=200$, costs $1,1$.
--   Paper action/agent $k$ is Lean index $k-1$.
-- source:
--   arXiv:2511.19358v1, Table 2 (p. 19), Table 5 (p. 23), proof of Proposition 6.1 (p. 24), Example A.1 (p. 26)

import Mathlib
import Definitions.hex_8f.hex_de.Def_BlackBoxContracts_Model

set_option autoImplicit false

namespace BlackBoxContracts

/-!
# The explicit instances of Sections 4–6 and Appendix A (arXiv:2511.19358v1)

All four instances except Table 5 are binary-action instances: every agent owns exactly one action, so
agents and actions are the same type and `owner = id`.
-/

/-- `![a, b, c]` indexed by a natural number `k ∈ {0, 1, 2}` (`c` for `k ≥ 2`). -/
def pick3 (k : ℕ) (a b c : ℝ) : ℝ := if k = 0 then a else if k = 1 then b else c

/-! ## Table 2 (Proposition 4.1, Claims 4.2–4.4, p. 19) -/

/-- The `2n + 2` agents `{x, y} ∪ [2n]` of Proposition 4.1: `x = inl 0`, `y = inl 1`, and the
element `j + 1` of `[2n]` is `inr j`. -/
abbrev Agents2 (n : ℕ) := Fin 2 ⊕ Fin (2 * n)

/-- `|S ∩ {x, y}|`. -/
def cntXY {n : ℕ} (S : Finset (Agents2 n)) : ℕ := (Finset.univ.filter fun j : Fin 2 => Sum.inl j ∈ S).card

/-- `|S ∩ [2n]|`. -/
def cnt2n {n : ℕ} (S : Finset (Agents2 n)) : ℕ :=
  (Finset.univ.filter fun j : Fin (2 * n) => Sum.inr j ∈ S).card

/-- `[n] ⊆ S`: the first `n` elements of `[2n]` belong to `S`. -/
def firstHalfIn {n : ℕ} (S : Finset (Agents2 n)) : Prop := ∀ j : Fin (2 * n), j.val < n → Sum.inr j ∈ S

instance {n : ℕ} (S : Finset (Agents2 n)) : Decidable (firstHalfIn S) := by
  unfold firstHalfIn; infer_instance

/-- **Table 2** (p. 19): the reward `f(S)` with `k = |S ∩ {x, y}|` and `i = |S ∩ [2n]|`:
* `i = 0`: `0, 4, 5` for `k = 0, 1, 2`;
* `0 < i < 2n − 1`: `2, 4, 5` plus `i/√n`;
* `i = 2n − 1` and `[n] ⊆ S` (the missing element is not in `[n]`): `2, 5, 5` plus `(2n−1)/√n`;
* `i = 2n − 1` and `[n] ⊄ S`: `3, 4, 6` plus `(2n−1)/√n`;
* `i = 2n`: `4, 6, 7` plus `(2n−1)/√n`. -/
noncomputable def table2Reward (n : ℕ) (S : Finset (Agents2 n)) : ℝ :=
  let k := cntXY S
  let i := cnt2n S
  if i = 0 then pick3 k 0 4 5
  else if i + 1 < 2 * n then pick3 k 2 4 5 + (i : ℝ) / Real.sqrt n
  else if i + 1 = 2 * n then
    (if firstHalfIn S then pick3 k 2 5 5 else pick3 k 3 4 6) + (2 * (n : ℝ) - 1) / Real.sqrt n
  else pick3 k 4 6 7 + (2 * (n : ℝ) - 1) / Real.sqrt n

/-- The costs of Proposition 4.1: `c_x = c_y = 0` and `c_i = 2/(3n)` for `i ∈ [2n]`. -/
noncomputable def table2Cost (n : ℕ) : Agents2 n → ℝ
  | Sum.inl _ => 0
  | Sum.inr _ => 2 / (3 * (n : ℝ))

/-- The binary-action instance of Proposition 4.1 (agents = actions, additive costs). -/
noncomputable def table2Model (n : ℕ) : Model (Agents2 n) (Agents2 n) :=
  Model.additive id (table2Reward n) (table2Cost n)

/-- The contract of Claim 4.4: `α_x = α_y = 0`, `α_i = 4/(9n)` for `i ∈ [2n]`. -/
noncomputable def claim44Contract (n : ℕ) : Agents2 n → ℝ
  | Sum.inl _ => 0
  | Sum.inr _ => 4 / (9 * (n : ℝ))

/-! ## Table 5 (Proposition 5.4, p. 23) -/

/-- The two agents of Proposition 5.4 (agent `1` is `0`, agent `2` is `1`). -/
abbrev Agents5 := Fin 2

/-- The three actions `1, 2, 3` of Proposition 5.4 are `0, 1, 2`; `A_1 = {1, 2}`, `A_2 = {3}`. -/
def owner5 : Fin 3 → Agents5 := fun j => if j.val = 2 then 1 else 0

/-- **Table 5** (p. 23): `f(∅) = f({1}) = f({3}) = 0`, `f({2}) = f({1,3}) = f({2,3}) = 1`,
`f({1,2}) = 5.5`, `f({1,2,3}) = 10` (action `k` of the paper is `k − 1` here). -/
noncomputable def table5Reward (S : Finset (Fin 3)) : ℝ :=
  if (0 : Fin 3) ∈ S ∧ (1 : Fin 3) ∈ S ∧ (2 : Fin 3) ∈ S then 10
  else if (0 : Fin 3) ∈ S ∧ (1 : Fin 3) ∈ S then 11 / 2
  else if (1 : Fin 3) ∈ S ∨ ((0 : Fin 3) ∈ S ∧ (2 : Fin 3) ∈ S) then 1
  else 0

/-- The costs of Proposition 5.4: `c(1) = 0.75`, `c(2) = 8.5`, `c(3) = 0.25`. -/
noncomputable def table5Cost : Fin 3 → ℝ := ![3 / 4, 17 / 2, 1 / 4]

/-- The instance of Proposition 5.4. -/
noncomputable def table5Model : Model Agents5 (Fin 3) := Model.additive owner5 table5Reward table5Cost

/-! ## Proposition 6.1 (p. 24) -/

/-- **The reward of Proposition 6.1** (agents `1, 2, 3, 4` are `0, 1, 2, 3`): the monotone closure
(`f(S)` = the largest value assigned to a subset of `S`, `0` if none) of
`f({1,2}) = 2`, `f({1,3}) = f({2,4}) = 1`, `f({1,2,3}) = f({1,2,4}) = ϕ + 1`, `ϕ = (1 + √5)/2`. -/
noncomputable def goldenReward (S : Finset (Fin 4)) : ℝ :=
  if ((0 : Fin 4) ∈ S ∧ (1 : Fin 4) ∈ S ∧ (2 : Fin 4) ∈ S) ∨ ((0 : Fin 4) ∈ S ∧ (1 : Fin 4) ∈ S ∧ (3 : Fin 4) ∈ S)
  then Real.goldenRatio + 1
  else if (0 : Fin 4) ∈ S ∧ (1 : Fin 4) ∈ S then 2
  else if ((0 : Fin 4) ∈ S ∧ (2 : Fin 4) ∈ S) ∨ ((1 : Fin 4) ∈ S ∧ (3 : Fin 4) ∈ S) then 1
  else 0

/-- The costs of Proposition 6.1: `c(1) = c(2) = 1`, `c(3) = c(4) = 0`. -/
noncomputable def goldenCost : Fin 4 → ℝ := ![1, 1, 0, 0]

/-- The binary-action instance of Proposition 6.1. -/
noncomputable def goldenModel : Model (Fin 4) (Fin 4) := Model.additive id goldenReward goldenCost

/-! ## Example A.1 (p. 26) -/

/-- **Example A.1**: two agents with one action each, `f(∅) = 0`, `f({1}) = f({2}) = 180`,
`f({1,2}) = 200`. -/
noncomputable def separationReward (S : Finset (Fin 2)) : ℝ :=
  if S.card = 0 then 0 else if S.card = 1 then 180 else 200

/-- The costs of Example A.1: `c(1) = c(2) = 1`. -/
noncomputable def separationCost : Fin 2 → ℝ := fun _ => 1

/-- The binary-action instance of Example A.1. -/
noncomputable def separationModel : Model (Fin 2) (Fin 2) :=
  Model.additive id separationReward separationCost

end BlackBoxContracts


