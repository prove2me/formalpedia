-- Prove2me | Definitions.hex_d2.hex_0a.Def_NLTMGauged_Code
-- name    : NLTMGauged_Code
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:24:09.658532+00:00
-- url     : https://prove2.me/theorems/d20a8086-a977-59f8-837e-c0dadb8f031d
-- title:
--   Code distance d(C) ∈ ℕ∞, error spaces V_j and the distance operator Δ_C (Eqs. (5)-(6))
-- statement:
--   For a code $\mathcal C$ (a subspace of the qubit space on sites $V$, $N=|V|$) with orthogonal projector $P_{\mathcal C}$:
--   1. $d(\mathcal C)\in\mathbb N\cup\{\infty\}$ is the least $|\mathrm{supp}\,O|$ over operators $O$ with $P_{\mathcal C}OP_{\mathcal C}$ not a scalar multiple of $P_{\mathcal C}$, and $\infty$ when there is no such $O$.
--   2. $V_j=\mathrm{span}\{E|\psi\rangle:|\psi\rangle\in\mathcal C,\ |\mathrm{supp}\,E|\le j\}$ (all operators $E$ of weight at most $j$).
--   3. $\Delta_{\mathcal C}=\sum_{j=0}^{N-1}(I-\Pi_{V_j})$.
--   4. `SupportedWithAux g R` (used in Lemma 8): an operator on $n$ qubits $\otimes\,\mathbb C^{d_A}$ of the form $g'\otimes I_{R^c}$ with $g'$ acting on the qubits $R$ and the auxiliary system.
--
--   **Formalization Note** $d(\mathcal C)=\infty$ when no operator is detected (e.g. $\dim\mathcal C=1$), so hypotheses such as $2t<d(\mathcal C)$ hold there. Restricting $E$ to Pauli errors gives the same $V_j$ (the paper's remark); the definition uses all operators.
-- source:
--   Wei, Han, Li, Liu, NLTM Hamiltonians from gauged sheaf quantum locally testable codes, arXiv:2609.40220v1, Section 2.2, Eqs. (5)-(6), p. 4

import Mathlib
import Definitions.hex_4f.hex_67.Def_NLTMGauged_Qudit

/-!
# Code distance, error spaces and the distance operator

arXiv:2609.40220v1, Section 2.2, Eqs. (5)-(6), p. 4 (PDF 6).

A code is a subspace `C` of the qubit space on the sites `V`; `P_C = projOnto C`.

* `codeDistance C`: the least support size of an operator `O` with `P_C O P_C ∉ ℂ·P_C`, as an
  element of `ℕ∞`; it is `⊤` when no operator is detected (for instance `dim C = 1`).
* `errorSpace C j = V_j = span{E|ψ⟩ : ψ ∈ C, |supp E| ≤ j}` (all operators `E` of weight `≤ j`;
  Pauli errors span the same space).
* `SupportedWithAux g R`: an operator on `n` qubits ⊗ an auxiliary system that acts on at most
  the qubits `R` (used in Lemma 8).
* `distOp C = Δ_C = Σ_{j=0}^{N-1} (I − Π_{V_j})`, `N = |V|`.
-/

open Matrix

namespace NLTMGauged

/-- `P_C O P_C` is a scalar multiple of `P_C`. -/
def IsCompressedScalar {V : Type} [Fintype V] [DecidableEq V]
    (C : Submodule ℂ ((V → Fin 2) → ℂ)) (O : QOp V) : Prop :=
  ∃ c : ℂ, projOnto C * O * projOnto C = c • projOnto C

/-- The code distance `d(C) ∈ ℕ∞`: the least `|supp O|` over operators `O` with `P_C O P_C` not a
scalar multiple of `P_C` (`⊤` if there is none). -/
noncomputable def codeDistance {V : Type} [Fintype V] [DecidableEq V]
    (C : Submodule ℂ ((V → Fin 2) → ℂ)) : ℕ∞ :=
  ⨅ (O : QOp V) (_ : ¬ IsCompressedScalar C O), (((opSupport (d := fun _ : V => 2) O).card : ℕ) : ℕ∞)

/-- `V_j = span{E|ψ⟩ : ψ ∈ C, |supp E| ≤ j}`. -/
def errorSpace {V : Type} [Fintype V] [DecidableEq V] (C : Submodule ℂ ((V → Fin 2) → ℂ))
    (j : ℕ) : Submodule ℂ ((V → Fin 2) → ℂ) :=
  Submodule.span ℂ {φ | ∃ E : QOp V, ∃ ψ ∈ C,
    (opSupport (d := fun _ : V => 2) E).card ≤ j ∧ φ = E *ᵥ ψ}

/-- The distance operator `Δ_C = Σ_{j=0}^{N-1} (I − Π_{V_j})` with `N` the number of qubits. -/
noncomputable def distOp {V : Type} [Fintype V] [DecidableEq V]
    (C : Submodule ℂ ((V → Fin 2) → ℂ)) : QOp V :=
  ∑ j ∈ Finset.range (Fintype.card V), (1 - projOnto (errorSpace C j))

open scoped Classical in
/-- An operator on `n` qubits and an auxiliary system `ℂ^{dA}` acting on at most the qubits `R`
(and arbitrarily on the auxiliary system): `g = g' ⊗ I_{R^c}` with `g'` on `R` and `A`. -/
def SupportedWithAux {n dA : ℕ}
    (g : Matrix ((Fin n → Fin 2) × Fin dA) ((Fin n → Fin 2) × Fin dA) ℂ) (R : Finset (Fin n)) :
    Prop :=
  ∃ A : Matrix ((R → Fin 2) × Fin dA) ((R → Fin 2) × Fin dA) ℂ,
    g = Matrix.of fun x y =>
      if ∀ v, v ∉ R → x.1 v = y.1 v then A (fun v => x.1 v, x.2) (fun v => y.1 v, y.2) else 0

end NLTMGauged


