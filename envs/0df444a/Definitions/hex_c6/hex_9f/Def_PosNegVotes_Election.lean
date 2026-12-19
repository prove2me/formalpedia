-- Prove2me | Definitions.hex_c6.hex_9f.Def_PosNegVotes_Election
-- name    : PosNegVotes_Election
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-18T17:29:05.737715+00:00
-- url     : https://prove2.me/theorems/c69f5ae0-6ce1-5ad4-90ff-949e7c9d6a4c
-- title:
--   Elections with positive and negative votes, $A_c$, $D_c$, $A_S$, $D_S$, the restricted election $E_T$ and rules
-- statement:
--   An **election** $E = (C, V, k, B)$ has a finite set of candidates $C = \{c_1, \dots, c_m\}$, a nonempty set of voters $V = \{1, \dots, n\}$, an integer $k \le m$ bounding the number of elected candidates, and for every voter $i$ a ballot $B_i = (A_i, D_i)$ with $A_i, D_i \subseteq C$ and $A_i \cap D_i = \emptyset$: $A_i$ are the candidates voter $i$ approves, $D_i$ those she disapproves (vetoes).
--
--   For a candidate $c$, $A_c = \{i : c \in A_i\}$ and $D_c = \{i : c \in D_i\}$ are its approvers and disapprovers. For a group $S \subseteq V$, $A_S = \bigcap_{i \in S} A_i$ and $D_S = \bigcap_{i \in S} D_i$ are the commonly approved and commonly disapproved candidates.
--
--   For $T \subseteq C$, $E_T$ is the election obtained from $E$ by replacing every $D_i$ with $D_i \cap T$ (only vetoes against candidates of $T$ are kept).
--
--   A **rule** maps every election to a committee $W \subseteq C$; it is an election rule if $|R(E)| \le k$ for every $E$.
--
--   **Formalization Note** Voters and candidates are finite types ($n = |V| \ge 1$, $m = |C|$). The empty intersections are $A_\emptyset = D_\emptyset = C$.
-- source:
--   Kraiczy, Papasotiropoulos, Pierczyński, Skowron, Proportional Committee Elections with Positive and Negative Votes, arXiv:2503.01985v2, §2, PDF p. 5; §3.3, PDF p. 13

import Mathlib

namespace PosNegVotes

/-- An **election with positive and negative votes** `E = (C, V, k, B)` (Kraiczy, Papasotiropoulos,
Pierczyński, Skowron, *Proportional Committee Elections with Positive and Negative Votes*,
arXiv:2503.01985v2, §2, PDF p. 5): a finite set of candidates `C = {c₁, …, c_m}`, a set of voters
`V = {1, …, n}`, an integer `k ⩽ m` bounding the number of elected candidates, and for every voter
`i` a ballot `B_i = (A_i, D_i)` with `A_i, D_i ⊆ C` and `A_i ∩ D_i = ∅` (`A_i` approved,
`D_i` disapproved/vetoed candidates).

**Formalization Note** Voters and candidates are finite types `V`, `C` (`n = |V|`, `m = |C|`).
`V = {1, …, n}` is a nonempty voter set (`voters_nonempty`); every proportionality notion of the
paper divides by `n`. -/
structure Election (V C : Type*) [Fintype V] [Fintype C] where
  /-- the bound `k` on the number of elected (positive) candidates -/
  k : ℕ
  /-- the approval set `A_i` of voter `i` -/
  A : V → Finset C
  /-- the disapproval set `D_i` of voter `i` -/
  D : V → Finset C
  /-- `A_i ∩ D_i = ∅` -/
  disjoint_AD : ∀ i, Disjoint (A i) (D i)
  /-- `k ⩽ m` -/
  k_le_card : k ≤ Fintype.card C
  /-- `V = {1, …, n}` is nonempty -/
  voters_nonempty : 0 < Fintype.card V

namespace Election

variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
variable (E : Election V C)

/-- `A_c = {i ∈ V : c ∈ A_i}`, the voters approving `c` (PDF p. 5). -/
def approvers (c : C) : Finset V := Finset.univ.filter (fun i => c ∈ E.A i)

/-- `D_c = {i ∈ V : c ∈ D_i}`, the voters disapproving `c` (PDF p. 5). -/
def disapprovers (c : C) : Finset V := Finset.univ.filter (fun i => c ∈ E.D i)

/-- `A_S = ⋂_{i ∈ S} A_i`, the candidates commonly approved by `S` (PDF p. 5).

**Formalization Note** The empty intersection is `C` (`A_∅ = C`). -/
def commonApproved (S : Finset V) : Finset C := Finset.univ.filter (fun c => ∀ i ∈ S, c ∈ E.A i)

/-- `D_S = ⋂_{i ∈ S} D_i`, the candidates commonly disapproved by `S` (PDF p. 5).

**Formalization Note** The empty intersection is `C` (`D_∅ = C`). -/
def commonDisapproved (S : Finset V) : Finset C :=
  Finset.univ.filter (fun c => ∀ i ∈ S, c ∈ E.D i)

/-- `E_T`: the election obtained from `E` by restricting disapprovals to `T ⊆ C`, i.e. replacing
each `D_i` by `D_i ∩ T` (§3.3, PDF p. 13). -/
def restrictVetoes (T : Finset C) : Election V C where
  k := E.k
  A := E.A
  D := fun i => E.D i ∩ T
  disjoint_AD := fun i => (E.disjoint_AD i).mono_right Finset.inter_subset_left
  k_le_card := E.k_le_card
  voters_nonempty := E.voters_nonempty

end Election

/-- An **election rule** maps every election to a committee (§2, PDF p. 5; the resolute rules
`R` of §3.3, PDF p. 13). -/
abbrev Rule (V C : Type*) [Fintype V] [Fintype C] := Election V C → Finset C

/-- A rule returns at most `k` candidates on every election (§2, PDF p. 5). -/
def IsRule {V C : Type*} [Fintype V] [Fintype C] (R : Rule V C) : Prop :=
  ∀ E : Election V C, (R E).card ≤ E.k

end PosNegVotes


