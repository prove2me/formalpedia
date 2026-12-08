-- Prove2me | Definitions.hex_de.hex_ec.Def_NLTMGauged_EnergyBarrier
-- name    : NLTMGauged_EnergyBarrier
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:25:01.595343+00:00
-- url     : https://prove2.me/theorems/deec19f0-5b87-5d57-a7f1-4b25ceb558ba
-- title:
--   Syndromes, single-site Pauli paths, nontrivial logical Paulis and the energy barrier B (Definition 13)
-- statement:
--   For a check list $S_1,\dots,S_m$ of commuting ternary Paulis and a ternary Pauli $P$: the syndrome $\sigma(P)\in\mathbb F_3^m$ is defined by $S_iP=\omega^{\sigma(P)_i}PS_i$; $|\sigma(P)|$ is the number of listed checks (redundant ones included) that do not commute with $P$. A **single-site Pauli path** is a sequence $P_0=I,P_1,\dots,P_T$ of ternary Paulis with each $P_jP_{j-1}^\dagger$ supported on at most one site. A **nontrivial logical Pauli** commutes with every check and is not a scalar multiple of an element of the stabilizer group. The **energy barrier** is
--   $$B=\min_{\{P_j\}\text{ single-site path},\ P_T\text{ nontrivial logical}}\ \max_{0\le j\le T}|\sigma(P_j)|.$$
--
--   **Formalization Note** $B$ takes values in $\mathbb N\cup\{\infty\}$, and is $\infty$ when no nontrivial logical Pauli exists; the paper defines $B$ only when one exists, which is the case $k\ge1$ used in every statement.
-- source:
--   Wei, Han, Li, Liu, NLTM Hamiltonians from gauged sheaf quantum locally testable codes, arXiv:2609.40220v1, Definition 13, p. 26

import Mathlib
import Definitions.hex_6f.hex_33.Def_NLTMGauged_EmbeddedHam

/-!
# Syndromes and the energy barrier (Definition 13)

arXiv:2609.40220v1, Definition 13, p. 26 (PDF 28).

For a check list `S_1, …, S_m` of commuting ternary Paulis and a ternary Pauli `P`:
* `syndrome S P ∈ F₃^m` with `S_i P = ω^{σ(P)_i} P S_i`;
* `syndromeWeight S P = |σ(P)|`, the number of checks (redundant ones included) not commuting
  with `P`;
* a single-site Pauli path `P_0 = I, P_1, …, P_T` of ternary Paulis with each `P_j P_{j−1}†`
  supported on at most one site;
* a nontrivial logical Pauli: `σ(P) = 0` and `P` is not a scalar multiple of an element of the
  stabilizer group;
* `energyBarrier S = min over single-site paths ending at a nontrivial logical of
  max_j |σ(P_j)|`, valued in `ℕ∞` (`⊤` when no nontrivial logical exists; the paper defines `B`
  only when one exists, which holds for `k ≥ 1`).
-/

open Matrix

namespace NLTMGauged

/-- The syndrome `σ(P) ∈ F₃^m`: `σ(P)_i = a` when `S_i P = ω^a P S_i`. -/
noncomputable def syndrome {n : ℕ} {κ : Type} (S : κ → QtOp n) (P : QtOp n) : κ → ZMod 3 :=
  open scoped Classical in
  fun i => if S i * P = P * S i then 0 else if S i * P = omega3 • (P * S i) then 1 else 2

open scoped Classical in
/-- `|σ(P)|`: the number of listed checks that do not commute with `P`. -/
noncomputable def syndromeWeight {n : ℕ} {κ : Type} [Fintype κ] (S : κ → QtOp n) (P : QtOp n) :
    ℕ :=
  (Finset.univ.filter fun i => S i * P ≠ P * S i).card

/-- A single-site Pauli path `P_0 = I, P_1, …, P_T`: ternary Paulis with every `P_j P_{j−1}†`
supported on at most one site. -/
noncomputable def IsSingleSitePath {n T : ℕ} (P : Fin (T + 1) → QtOp n) : Prop :=
  P 0 = 1 ∧ (∀ j, IsGenPauli (P j)) ∧
    ∀ j : Fin T, (opSupport (d := fun _ : Fin n => 3) (P j.succ * (P j.castSucc)ᴴ)).card ≤ 1

/-- A nontrivial logical Pauli: a ternary Pauli commuting with every check that is not a scalar
multiple of an element of the stabilizer group. -/
def IsNontrivialLogical {n : ℕ} {κ : Type} (S : κ → QtOp n) (P : QtOp n) : Prop :=
  IsGenPauli P ∧ (∀ i, S i * P = P * S i) ∧ ¬ ∃ c : ℂ, ∃ g ∈ stabGroup S, P = c • g

/-- The energy barrier `B` of the check list (Eq. (132)), in `ℕ∞`. -/
noncomputable def energyBarrier {n : ℕ} {κ : Type} [Fintype κ] (S : κ → QtOp n) : ℕ∞ :=
  ⨅ (T : ℕ) (P : Fin (T + 1) → QtOp n)
    (_ : IsSingleSitePath P ∧ IsNontrivialLogical S (P (Fin.last T))),
    ((Finset.univ.sup fun j => syndromeWeight S (P j) : ℕ) : ℕ∞)

end NLTMGauged


