-- Prove2me | Definitions.hex_f4.hex_b2.Def_NLTMGauged_SyndromeSectors
-- name    : NLTMGauged_SyndromeSectors
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:25:42.654322+00:00
-- url     : https://prove2.me/theorems/f4b22874-99ea-5304-8ddc-8c3035f34522
-- title:
--   Syndrome sectors C_s, realizable syndromes Ξ_t, low-energy sectors Q^qutrit_t, Q^legal_t (Eqs. (153)-(154))
-- statement:
--   For a qutrit check list $S_1,\dots,S_m$ and $s\in\mathbb F_3^m$: $C_s=\{\psi:S_i\psi=\omega^{s_i}\psi\ \forall i\}$; $|s|$ is the number of nonzero entries; $\Xi_t=\{s:C_s\ne0,\ |s|\le t\}$; $Q^{\rm qutrit}_t=\bigoplus_{s\in\Xi_t}C_s$; $G^{\rm qutrit}_t=\mathbb C^{\Xi_t}$ with abstract orthonormal basis $|s\rangle$; $Q^{\rm legal}_t=J_{[n]}(Q^{\rm qutrit}_t)$. `tensorSub k G` is $\mathbb C^k\otimes G$ inside $\mathbb C^k\otimes\mathbb C^\iota$, and `blockImage W s` is $W(\mathbb C^k\otimes|s\rangle)$, the span of the columns $(a,s)$ of $W$.
--
--   **Formalization Note** $Q^{\rm qutrit}_t$ is written as the sum of the subspaces $C_s$, which are mutually orthogonal (different joint eigenvalues of commuting unitaries).
-- source:
--   Wei, Han, Li, Liu, NLTM Hamiltonians from gauged sheaf quantum locally testable codes, arXiv:2609.40220v1, Proof of Theorem 19 and Lemma 20, pp. 29-31

import Mathlib
import Definitions.hex_de.hex_ec.Def_NLTMGauged_EnergyBarrier

/-!
# Syndrome sectors of a qutrit check list (Eqs. (153)-(154))

arXiv:2609.40220v1, proof of Theorem 19 and Lemma 20, pp. 29-30 (PDF 31-32).

* `syndromeSector S s = C_s = {ψ : S_i ψ = ω^{s_i} ψ for all i}`, `s ∈ F₃^m`;
* `realizable S` = `Ξ = {s : C_s ≠ 0}`, `realizableLE S t` = `Ξ_t = {s ∈ Ξ : |s| ≤ t}`
  (`|s|` counts the nonzero entries, redundant checks included);
* `lowSector S t = Q^qutrit_t = ⊕_{s ∈ Ξ_t} C_s` (the sum of the `C_s`, which are mutually
  orthogonal); the auxiliary space `G^qutrit_t = ℂ^{Ξ_t}` is `{s // s ∈ realizableLE S t} → ℂ`;
* `legalLowSector S t = Q^legal_t = J_{[n]}(Q^qutrit_t)`;
* `tensorSub k G = ℂ^k ⊗ G` as a subspace of `Fin k × ι → ℂ`, for a subspace `G ≤ ι → ℂ`.
-/

open Matrix

namespace NLTMGauged

/-- The syndrome sector `C_s = {ψ : S_i ψ = ω^{s_i} ψ ∀ i}` (Eq. (153)). -/
noncomputable def syndromeSector {n : ℕ} {κ : Type} (S : κ → QtOp n) (s : κ → ZMod 3) :
    Submodule ℂ ((Fin n → Fin 3) → ℂ) :=
  ⨅ i, LinearMap.ker (Matrix.toLin' (S i - (omega3 ^ (s i).val) • (1 : QtOp n)))

open scoped Classical in
/-- The weight `|s|` of a syndrome: its number of nonzero entries. -/
noncomputable def synWeight {κ : Type} [Fintype κ] (s : κ → ZMod 3) : ℕ :=
  (Finset.univ.filter fun i => s i ≠ 0).card

open scoped Classical in
/-- `Ξ_t = {s : C_s ≠ 0, |s| ≤ t}` (Eq. (154)). -/
noncomputable def realizableLE {n : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (S : κ → QtOp n) (t : ℕ) : Finset (κ → ZMod 3) :=
  Finset.univ.filter fun s => syndromeSector S s ≠ ⊥ ∧ synWeight s ≤ t

/-- `Q^qutrit_t = ⊕_{s ∈ Ξ_t} C_s` (Eq. (154)). -/
noncomputable def lowSector {n : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (S : κ → QtOp n)
    (t : ℕ) : Submodule ℂ ((Fin n → Fin 3) → ℂ) :=
  ⨆ s ∈ realizableLE S t, syndromeSector S s

/-- `Q^legal_t = J_{[n]}(Q^qutrit_t)`. -/
noncomputable def legalLowSector {n : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (S : κ → QtOp n) (t : ℕ) : Submodule ℂ ((Fin n × Fin 2 → Fin 2) → ℂ) :=
  (lowSector S t).map (Matrix.toLin' (Jmap n))

/-- `ℂ^k ⊗ G ⊆ ℂ^k ⊗ ℂ^ι`, spanned by `|a⟩ ⊗ g` with `g ∈ G`. -/
def tensorSub {ι : Type} (k : ℕ) (G : Submodule ℂ (ι → ℂ)) : Submodule ℂ (Fin k × ι → ℂ) :=
  Submodule.span ℂ {f | ∃ a : Fin k, ∃ g ∈ G, f = fun p => if p.1 = a then g p.2 else 0}

/-- The columns `W(|a⟩ ⊗ |s⟩)`, `a < k`, of a matrix `W` indexed by `Fin k × σ`, span
`W(ℂ^k ⊗ |s⟩)`. -/
def blockImage {ι σ : Type} {k : ℕ} (W : Matrix ι (Fin k × σ) ℂ) (s : σ) :
    Submodule ℂ (ι → ℂ) :=
  Submodule.span ℂ (Set.range fun a : Fin k => fun x => W x (a, s))

end NLTMGauged


