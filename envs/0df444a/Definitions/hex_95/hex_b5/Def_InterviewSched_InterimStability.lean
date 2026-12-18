-- Prove2me | Definitions.hex_95.hex_b5.Def_InterviewSched_InterimStability
-- name    : InterviewSched_InterimStability
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:02:33.514976+00:00
-- url     : https://prove2.me/theorems/95b5c8df-f5f4-561e-a526-51496694485e
-- title:
--   Definitions 2.1-2.4, 3.1, F.1 — interim utilities, pairs that block, interim stability, interim like
-- statement:
--   A matching is a partial map from applicants to positions with no position used twice. Given an interview set $Z$, the interim utility $v^Z_{i,j}$ is the realized value if $(a_i,p_j)\in Z$ and $V_{i,j}$ otherwise (likewise $u^Z_{j,i}$). Being unmatched is strictly worse than every partner. $(a_i,p_j)$ blocks $\mu$ if $\mu(a_i)\ne p_j$, $p_j\succ^Z_{a_i}\mu(a_i)$ and $a_i\succ^Z_{p_j}\mu(p_j)$. $\mu$ is interim stable given $Z$ if every matched pair has interviewed and there is no blocking pair. For $(a_i,p_j)\in Z$, $a_i$ interim likes $p_j$ iff $v_{i,j}>V_{i,j}$, $p_j$ interim likes $a_i$ iff $u_{j,i}>U_{j,i}$; strong like uses $V_H$, $U_H$.
--
--   **Formalization Note.** The value of a current match lives in `WithBot ℝ` with "unmatched" $=\bot$, because a realized value can be $0$ (footnote 11: unmatched has "the minimal score"). A position's match is the least-index applicant mapped to it, unique for a matching.
-- source:
--   arXiv:2602.20358v2, Definitions 2.1-2.4, pp. 6-7; Definition 3.1, p. 9; Definition F.1, p. 53

import Mathlib
import Definitions.hex_c5.hex_0e.Def_InterviewSched_Instance

set_option autoImplicit false

open Classical

namespace InterviewSched

/-! Matchings, interview sets, interim utilities and preferences, pairs that block, interim
stability (Definitions 2.1-2.4, arXiv:2602.20358v2, pp. 6-7), interim like (Definition 3.1,
p. 9) and interim strong like (Definition F.1, p. 53). -/

variable {n m : ℕ}

/-- A matching, as the partial map applicants → positions (`none` = unmatched, the paper's
`µ(a) = a`). It is a matching (Section 2.2) when no position has two applicants
(`IsMatching`); a position's match is then determined (`partner`). -/
abbrev Matching (n m : ℕ) := Fin n → Option (Fin m)

/-- The empty matching. -/
def Matching.empty : Matching n m := fun _ => none

/-- At most one applicant per position (with the partial-map encoding this is conditions
(1)-(3) of the definition on p. 6). -/
def IsMatching (μ : Matching n m) : Prop :=
  ∀ i i' j, μ i = some j → μ i' = some j → i = i'

/-- The match of position `p_j` (`none` = unmatched): the least-index applicant mapped to it
(unique for a matching). -/
def partner (μ : Matching n m) (j : Fin m) : Option (Fin n) :=
  (List.finRange n).find? (fun i => decide (μ i = some j))

/-- An interview set `Z`: the set of pairs `(i, j)` that have met for an interview (each pair at
most once). The results of the interview of `(a_i, p_j)` are read from the realization:
`v_{i,j} = ω.1 i j`, `u_{j,i} = ω.2 j i`. -/
abbrev InterviewSet (n m : ℕ) := Finset (Fin n × Fin m)

/-- Interim utility `v^Z_{i,j}` (Definition 2.1): the realized value if `(a_i, p_j) ∈ Z`, the
prior mean `V_{i,j}` otherwise. -/
noncomputable def vZ (I : Instance n m) (ω : ValueTable n m) (Z : InterviewSet n m)
    (i : Fin n) (j : Fin m) : ℝ :=
  if (i, j) ∈ Z then ω.1 i j else I.V i j

/-- Interim utility `u^Z_{j,i}` (Definition 2.1). -/
noncomputable def uZ (I : Instance n m) (ω : ValueTable n m) (Z : InterviewSet n m)
    (j : Fin m) (i : Fin n) : ℝ :=
  if (i, j) ∈ Z then ω.2 j i else I.U j i

/-- Applicant `a_i`'s interim value of her current match `µ(a_i)`, in `WithBot ℝ`: being
unmatched is `⊥`, strictly below every position (Definition 2.2: an unmatched applicant
interim prefers every position; a realized value may be `0`, so "unmatched" is not the
value `0`). -/
noncomputable def appVal (I : Instance n m) (ω : ValueTable n m) (Z : InterviewSet n m)
    (μ : Matching n m) (i : Fin n) : WithBot ℝ :=
  match μ i with
  | none => ⊥
  | some j => ((vZ I ω Z i j : ℝ) : WithBot ℝ)

/-- Position `p_j`'s interim value of its current match `µ(p_j)` (`⊥` when unmatched). -/
noncomputable def posVal (I : Instance n m) (ω : ValueTable n m) (Z : InterviewSet n m)
    (μ : Matching n m) (j : Fin m) : WithBot ℝ :=
  match partner μ j with
  | none => ⊥
  | some i => ((uZ I ω Z j i : ℝ) : WithBot ℝ)

/-- Blocking pair (Definition 2.3): `µ(a_i) ≠ p_j`, `p_j ≻^Z_{a_i} µ(a_i)` and
`a_i ≻^Z_{p_j} µ(p_j)` (strict interim preferences; an unmatched agent strictly prefers every
partner). -/
def IsBlockingPair (I : Instance n m) (ω : ValueTable n m) (Z : InterviewSet n m)
    (μ : Matching n m) (i : Fin n) (j : Fin m) : Prop :=
  μ i ≠ some j ∧ appVal I ω Z μ i < ((vZ I ω Z i j : ℝ) : WithBot ℝ) ∧
    posVal I ω Z μ j < ((uZ I ω Z j i : ℝ) : WithBot ℝ)

/-- Interim-stable matching given `Z` (Definition 2.4): `µ` is a matching, all matched pairs
have interviewed each other, and there is no blocking pair w.r.t. the interim utilities. -/
def IsInterimStable (I : Instance n m) (ω : ValueTable n m) (Z : InterviewSet n m)
    (μ : Matching n m) : Prop :=
  IsMatching μ ∧ (∀ i j, μ i = some j → (i, j) ∈ Z) ∧ ∀ i j, ¬ IsBlockingPair I ω Z μ i j

/-- Definition 3.1: for `(a_i, p_j) ∈ Z`, `a_i` interim likes `p_j` iff `v^Z_{i,j} > V_{i,j}`
(a non-interviewed pair never "likes"). -/
def LikesApp (I : Instance n m) (ω : ValueTable n m) (Z : InterviewSet n m)
    (i : Fin n) (j : Fin m) : Prop :=
  (i, j) ∈ Z ∧ I.V i j < ω.1 i j

/-- Definition 3.1: for `(a_i, p_j) ∈ Z`, `p_j` interim likes `a_i` iff `u^Z_{j,i} > U_{j,i}`. -/
def LikesPos (I : Instance n m) (ω : ValueTable n m) (Z : InterviewSet n m)
    (j : Fin m) (i : Fin n) : Prop :=
  (i, j) ∈ Z ∧ I.U j i < ω.2 j i

/-- Definition 3.1: `a_i` and `p_j` interim like each other. -/
def LikeEachOther (I : Instance n m) (ω : ValueTable n m) (Z : InterviewSet n m)
    (i : Fin n) (j : Fin m) : Prop :=
  LikesApp I ω Z i j ∧ LikesPos I ω Z j i

/-- Definition F.1 (p. 53): `p_j` interim strong likes `a_i` iff `(a_i, p_j) ∈ Z` and
`u^Z_{j,i} > U_H`. -/
def StrongLikesPos (UH : ℝ) (ω : ValueTable n m) (Z : InterviewSet n m)
    (j : Fin m) (i : Fin n) : Prop :=
  (i, j) ∈ Z ∧ UH < ω.2 j i

/-- Definition F.1 (p. 53): `a_i` interim strong likes `p_j` iff `(a_i, p_j) ∈ Z` and
`v^Z_{i,j} > V_H`. -/
def StrongLikesApp (VH : ℝ) (ω : ValueTable n m) (Z : InterviewSet n m)
    (i : Fin n) (j : Fin m) : Prop :=
  (i, j) ∈ Z ∧ VH < ω.1 i j

/-- Number of interviews of applicant `a_i` in `Z`. -/
def appCount (Z : InterviewSet n m) (i : Fin n) : ℕ := (Z.filter fun p => p.1 = i).card

/-- Number of interviews of position `p_j` in `Z`. -/
def posCount (Z : InterviewSet n m) (j : Fin m) : ℕ := (Z.filter fun p => p.2 = j).card

/-- Number of unmatched positions of `µ`. -/
def unmatchedPositions (μ : Matching n m) : ℕ :=
  (Finset.univ.filter fun j : Fin m => partner μ j = none).card

end InterviewSched


