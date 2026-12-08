-- Prove2me | Definitions.hex_a6.hex_b9.Def_LocalInfoDeficit_BasisEntropy
-- name    : LocalInfoDeficit_BasisEntropy
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:08:20.494736+00:00
-- url     : https://prove2.me/theorems/a6b9ae11-b5e6-51ec-93c6-83c1e6a2b29c
-- title:
--   Shannon entropy, $H(\rho,B)$, the states $S_B$, dephasing $D_B$ and implementable product bases (IPB)
-- statement:
--   For an orthonormal basis $B=(b_i)$ of a finite-dimensional space:
--
--   - $H(\rho,B)=-\sum_ip_i\log_2p_i$ with $p_i=\langle b_i|\rho|b_i\rangle$ is the Shannon entropy of the diagonal of $\rho$ in $B$ (eq. (26)).
--   - $S_B$ is the set of states with eigenbasis $B$ (Lemma 1).
--   - $D_B(\rho)=\sum_i\langle b_i|\rho|b_i\rangle\,|b_i\rangle\langle b_i|$ is the full dephasing in $B$.
--
--   A basis $B$ of the total space is an **implementable product basis** (IPB) if the parties can dephase in it by CLOCC (p. 14; the eigenbasis of PC states, p. 12). Precisely, some CLOCC protocol $\Lambda$ that ends with every subsystem at one party, and some unitary $V$, satisfy $\Lambda(\rho)=V\,D_B(\rho)\,V^\dagger$ for every $\rho$. Every product of local bases is an IPB: each party dephases its subsystems in its local basis and sends them to one party.
--
--   **Formalization Note** A basis is given by the columns of a unitary $W$, with $p_i=(W^\dagger\rho W)_{ii}$. The IPB reading is the one Proposition 2's proof uses: the protocol produces a state of entropy $H(\rho,B)$ (eq. (27)) that is localized at one party.
-- source:
--   M. Horodecki, P. Horodecki, R. Horodecki, J. Oppenheim, A. Sen(De), U. Sen, B. Synak, Local versus non-local information in quantum information theory: formalism and phenomena, arXiv:quant-ph/0410090v1, Proposition 2, eqs. (24)-(27), and Lemma 1, p. 14; IPB, p. 12

import Mathlib
import Definitions.hex_35.hex_76.Def_LocalInfoDeficit_CLOCC

open Matrix

namespace LocalInfoDeficit

/-!
# Shannon entropy, `H(ρ,B)`, the states `S_B`, and implementable product bases

arXiv:quant-ph/0410090v1, Proposition 2 (eqs. (24)-(26)) and Lemma 1 (eq. (29)), p. 14; IPB, p. 12.

An orthonormal basis `B = (b_i)` of a finite-dimensional space `ℂ^ι` is given by a unitary `W`
whose columns are the `b_i`.

* `shannon2 p = −Σ_i p_i log₂ p_i` (with `0 log 0 = 0`).
* `basisEntropy W ρ = H(ρ,B)`, the Shannon entropy of the diagonal entries `p_i = ⟨b_i|ρ|b_i⟩`
  (eq. (26)).
* `diagIn W = S_B`, the density matrices with eigenbasis `B` (diagonal in `B`).
* `dephaseBasis W ρ = Σ_i ⟨b_i|ρ|b_i⟩ |b_i⟩⟨b_i|`, the full dephasing in `B`.
* `IsIPB own W` — `B` is an **implementable product basis**: Alice and Bob (all parties) "can
  dephase in" `B` by CLOCC (p. 14), and the dephased state is then localised. Formally: some valid
  CLOCC protocol `Λ` that ends with every subsystem held by one party, and some unitary `V`,
  satisfy `Λ(ρ) = V D_B(ρ) V†` for every `ρ`. Every product basis `⊗_X (local basis)` is an IPB
  (each party dephases its subsystems in its local basis and sends them to one party).
-/

/-- Shannon entropy in bits, `−Σ_i p_i log₂ p_i` (`0 log 0 = 0`). -/
noncomputable def shannon2 {ι : Type} [Fintype ι] (p : ι → ℝ) : ℝ :=
  -∑ i, p i * Real.logb 2 (p i)

/-- `H(ρ,B)`: the Shannon entropy of the diagonal of `ρ` in the basis of the columns of `W`
(eq. (26)). -/
noncomputable def basisEntropy {ι : Type} [Fintype ι] [DecidableEq ι] (W ρ : Matrix ι ι ℂ) : ℝ :=
  shannon2 fun i => ((Wᴴ * ρ * W) i i).re

/-- `S_B`: the density matrices diagonal in the basis of the columns of `W` (Lemma 1). -/
def diagIn {ι : Type} [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℂ) : Set (Matrix ι ι ℂ) :=
  {σ | QAlgorithms.IsDensityMatrix σ ∧
    ∃ q : ι → ℝ, σ = W * Matrix.diagonal (fun i => (q i : ℂ)) * Wᴴ}

/-- `D_B(ρ) = Σ_i ⟨b_i|ρ|b_i⟩ |b_i⟩⟨b_i|`: full dephasing in the basis of the columns of `W`. -/
def dephaseBasis {ι : Type} [Fintype ι] [DecidableEq ι] (W ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  W * Matrix.diagonal (fun i => (Wᴴ * ρ * W) i i) * Wᴴ

variable {J : Type} [Fintype J] [DecidableEq J] {P : Type} [Fintype P] [DecidableEq P]

/-- `B` (the columns of `W`) is an implementable product basis for the allocation `own`. -/
def IsIPB {d : J → ℕ} (own : J → P) (W : Matrix (Sp d) (Sp d) ℂ) : Prop :=
  W ∈ Matrix.unitaryGroup (Sp d) ℂ ∧
  ∃ l : Protocol P d, l.Valid own ∧ (∃ X : P, ∀ j, l.finalOwn own j = X) ∧
    ∃ V ∈ Matrix.unitaryGroup (Sp d) ℂ, ∀ ρ : Matrix (Sp d) (Sp d) ℂ,
      l.run ρ = V * dephaseBasis W ρ * Vᴴ

end LocalInfoDeficit


