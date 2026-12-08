-- Prove2me | Definitions.hex_2a.hex_e8.Def_TriangleMagic_Channel
-- name    : TriangleMagic_Channel
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:31:30.06195+00:00
-- url     : https://prove2.me/theorems/2ae86334-223c-58bd-b1a3-314c3bd8a879
-- title:
--   Quantum channels (Kraus form), the Choi state $(I_n\otimes\mathcal C)(\Phi^+_n)$ and channel-assisted single-qubit magic generation
-- statement:
--   A **quantum channel** $\mathcal C$ from $n$ to $m$ qubits is a map $\mathcal C(X)=\sum_{i=1}^rK_iXK_i^\dagger$ with $\sum_iK_i^\dagger K_i=I$ (Kraus form of a completely positive trace-preserving map). Its **Choi state** is $(I_n\otimes\mathcal C)(\Phi^+_n)$ with $|\Phi^+_n\rangle=2^{-n/2}\sum_i|i\rangle|i\rangle$, an $(n+m)$-qubit operator with entries $\langle a\,b|(I_n\otimes\mathcal C)(\Phi^+_n)|a'\,b'\rangle=2^{-n}\langle b|\mathcal C(|a\rangle\langle a'|)|b'\rangle$ (the first $n$ qubits are the reference).
--
--   $(\mathcal C\otimes\mathrm{id}_k)(\sigma)$ applies $\mathcal C$ once to the first $n$ of $n+k$ qubits. The channel can be used to **non-deterministically produce a single-qubit magic state** by stabilizer operations if for some $k$ and some stabilizer input $\sigma\in\mathrm{STAB}_{n+k}$ a stabilizer protocol with post-selection (definition `Protocol`) maps $(\mathcal C\otimes\mathrm{id}_k)(\sigma)$ to a magic single-qubit output.
--
--   **Formalization Note** In finite dimension the Kraus form is equivalent to complete positivity plus trace preservation. Stabilizer operations performed before the channel act on a stabilizer input and produce a (scaled) stabilizer state, so they are covered by the choice of $\sigma$.
-- source:
--   Liu, Haug, Ye, Liu, Roth, arXiv:2512.16777v2, Corollary 1, p. 3; Appendix B 2, p. 11

import Mathlib
import Definitions.hex_76.hex_74.Def_TriangleMagic_Protocol

set_option autoImplicit false

open scoped Matrix

/-!
# Quantum channels, Choi states and channel-assisted magic generation

arXiv:2512.16777v2, Corollary 1, p. 3; Appendix B 2, Eqs. (B2)-(B3), p. 11.
-/

namespace TriangleMagic

open QThermalClassical QThermalClassical.Supplement

/-- A quantum channel (completely positive, trace-preserving map) from `n` to `m` qubits, in
Kraus form: `C(X) = ∑ᵢ Kᵢ X Kᵢ†` with `∑ᵢ Kᵢ† Kᵢ = I` (finitely many Kraus operators). -/
def IsChannel {n m : ℕ} (C : Mat n → Mat m) : Prop :=
  ∃ (r : ℕ) (K : Fin r → Matrix (Fin m → Bool) (Fin n → Bool) ℂ),
    (∀ X, C X = ∑ i, K i * X * (K i)ᴴ) ∧ ∑ i, (K i)ᴴ * K i = 1

/-- The Choi state `(I_n ⊗ C)(Φ⁺_n)`, `|Φ⁺_n⟩ = 2^{−n/2} ∑ᵢ |i⟩|i⟩` (Corollary 1, (B2)), on
`n + m` qubits: the first `n` qubits are the reference, the last `m` the channel output. Its
entries are `⟨a b|(I ⊗ C)(Φ⁺)|a' b'⟩ = 2^{−n} ⟨b|C(|a⟩⟨a'|)|b'⟩`. -/
noncomputable def choiState {n m : ℕ} (C : Mat n → Mat m) : Mat (n + m) :=
  Matrix.of fun x y =>
    ((2 : ℂ) ^ n)⁻¹ *
      C (Matrix.single (splitEquiv n m x).1 (splitEquiv n m y).1 1)
        (splitEquiv n m x).2 (splitEquiv n m y).2

/-- `(C ⊗ id_k)(σ)`: one use of the channel `C` on the first `n` of `n + k` qubits. -/
def applyFirst {n m k : ℕ} (C : Mat n → Mat m) (σ : Mat (n + k)) : Mat (m + k) :=
  Matrix.of fun x y =>
    C (Matrix.of fun u v =>
        σ ((splitEquiv n k).symm (u, (splitEquiv m k x).2))
          ((splitEquiv n k).symm (v, (splitEquiv m k y).2)))
      (splitEquiv m k x).1 (splitEquiv m k y).1

/-- The channel `C` can be used (once) to non-deterministically produce a single-qubit magic
state by stabilizer operations (Corollary 1, p. 3): a stabilizer input `σ ∈ STAB_{n+k}` on
`n + k` qubits, `C` applied to its first `n` qubits, then a stabilizer protocol with
post-selection to one qubit whose output is magic. -/
def ChannelConvertible {n m : ℕ} (C : Mat n → Mat m) : Prop :=
  ∃ (k : ℕ) (σ : Mat (n + k)), σ ∈ (STAB : Set (Mat (n + k))) ∧
    ∃ τ : Mat 1, StabReach ⟨m + k, applyFirst C σ⟩ ⟨1, τ⟩ ∧ IsMagicOutput τ

end TriangleMagic


