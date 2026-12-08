-- Prove2me | Definitions.hex_f1.hex_7e.Def_EisertEntQIT_NonlocalGates_Implements
-- name    : EisertEntQIT_NonlocalGates_Implements
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:07:01.669801+00:00
-- url     : https://prove2.me/theorems/f17e934b-7d89-5a1b-aab3-c9b2034eee64
-- title:
--   Non-local implementation of a joint unitary, E(σ ⊗ ω) = UσU† ⊗ ω′ (Eq. (4.1)), and the initial state of e shared ebits
-- statement:
--   Each party holds one data qubit (the system $\mathcal H=\bigotimes_p\mathbb C^2$ on which the gate acts) and an auxiliary system $\mathbb C^A$ (together the system $\mathcal K$). A state is a positive semidefinite operator of trace one. A protocol $P$ with LOCC operation $E$ **implements** the gate $U$ with initial auxiliary state $\omega$ if for every state $\sigma$ of $\mathcal H$ there is a state $\omega'$ of $\mathcal K$ with
--   $$E(\sigma\otimes\omega)=U\sigma U^\dagger\otimes\omega' \qquad(4.1).$$
--
--   **Shared ebits.** With $e$ ebits and $m$ work qubits per party, every party's auxiliary system is $e+m$ qubits. Ebit $k$ is shared by the parties $\mathrm{pr}(k)=(p,q)$: slot $k$ of $p$ and slot $k$ of $q$ are in $(|00\rangle+|11\rangle)/\sqrt2$ (p. 80), slot $k$ of every other party is $|0\rangle$, and all work qubits are $|0\rangle$. The initial state of $e$ shared ebits is the product of these $e$ maximally entangled states (p. 83: "the pure initial state of the auxiliary quantum systems … is a product of … maximally entangled states in $\mathbb C^2\otimes\mathbb C^2$ each").
--
--   **Formalization Note** In (4.1) $\omega'$ is chosen after $\sigma$ (the literal "for all $\sigma$ …, with $\omega'\in S(\mathcal K)$"); by linearity of $E$ the $\omega'$ is then the same for all $\sigma$, so the other quantifier order is equivalent. The pairs $\mathrm{pr}(k)$ are arbitrary, as footnote 3 (p. 83) allows; a statement that a protocol uses "$e$ shared ebits" also asks that each pair consists of two different parties. Work qubits start in $|0\rangle$, which is a local, unentangled resource.
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, §4.1, Eq. (4.1), p. 77; p. 80; p. 83 and footnote 3

import Mathlib
import Definitions.hex_5e.hex_99.Def_EisertEntQIT_NonlocalGates_Protocol

open Matrix
open scoped ComplexOrder

namespace EisertEntQIT.NonlocalGates

/-!
# Non-local implementation of a joint unitary (Eq. (4.1)) and shared ebits

Eisert, *Entanglement in Quantum Information Theory*, arXiv:quant-ph/0610253v1, §4.1, p. 77,
Eq. (4.1); §4.3, p. 80 (the ebit `(|00⟩ + |11⟩)/√2`); p. 83 ("two ebits … is taken to mean that
the pure initial state of the auxiliary quantum systems … is a product of two maximally
entangled states in `ℂ² ⊗ ℂ²` each").

Every party `p : ι` holds one data qubit (the system `H = ⊗_p ℂ²` the gate acts on) and an
auxiliary system `ℂ^A` (the system `K`). Its local system is `ℂ² ⊗ ℂ^A`, with basis `Fin 2 × A`.
A protocol `P` implements `U` with initial auxiliary state `ω` if
`E(σ ⊗ ω) = U σ U† ⊗ ω'` for every state `σ` of `H`, for a state `ω'` of `K` (Eq. (4.1)).

**Shared ebits.** With `e` ebits and `m` local work qubits, every party's auxiliary system is
`e + m` qubits, `A = (Fin e → Fin 2) × (Fin m → Fin 2)`. Ebit `k` is shared by the parties
`pr k = (p, q)`: slot `k` of `p` and slot `k` of `q` are in `(|00⟩ + |11⟩)/√2`, slot `k` of
every other party is `|0⟩`, and all work qubits are `|0⟩`. The initial auxiliary state is the
product of the `e` ebits, a pure state.
-/

/-- A state (density operator): positive semidefinite with trace one (p. 8). -/
def IsDensity {n : Type} [Fintype n] (ρ : Matrix n n ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- `σ ⊗ ω` on the joint system, where `σ` is an operator on the data qubits `⊗_p ℂ²` and `ω`
an operator on the auxiliary systems `⊗_p ℂ^A`, and party `p`'s local basis is `Fin 2 × A`. -/
def splitTensor {ι A : Type} (σ : Matrix (ι → Fin 2) (ι → Fin 2) ℂ)
    (ω : Matrix (ι → A) (ι → A) ℂ) : Matrix (ι → Fin 2 × A) (ι → Fin 2 × A) ℂ :=
  fun x y => σ (fun p => (x p).1) (fun p => (y p).1) * ω (fun p => (x p).2) (fun p => (y p).2)

/-- Eq. (4.1): the protocol `P` implements the gate `U` on the data qubits non-locally, using the
initial auxiliary state `ω`: for every state `σ` of the data qubits there is a state `ω'` of the
auxiliary systems with `E(σ ⊗ ω) = U σ U† ⊗ ω'`, where `E` is the LOCC operation of `P`. -/
def Implements {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]
    (U : Matrix (ι → Fin 2) (ι → Fin 2) ℂ) (ω : Matrix (ι → A) (ι → A) ℂ)
    (P : Protocol ι (Fin 2 × A)) : Prop :=
  ∀ σ : Matrix (ι → Fin 2) (ι → Fin 2) ℂ, IsDensity σ →
    ∃ ω' : Matrix (ι → A) (ι → A) ℂ, IsDensity ω' ∧
      run P (splitTensor σ ω) = splitTensor (U * σ * Uᴴ) ω'

/-- A party's auxiliary qubits when `e` ebits are shared and `m` local work qubits are used:
`e` ebit slots and `m` work qubits. -/
abbrev EbitAnc (e m : ℕ) := (Fin e → Fin 2) × (Fin m → Fin 2)

/-- The state vector of `e` shared ebits, ebit `k` between the parties `pr k`: amplitude
`(1/√2)^e` on the auxiliary basis states `a` in which both holders of ebit `k` have the same bit
in slot `k`, every other party has `0` in slot `k`, and every work qubit is `0`; amplitude `0`
otherwise. -/
noncomputable def ebitVec {ι : Type} [Fintype ι] [DecidableEq ι] {e : ℕ} (pr : Fin e → ι × ι)
    (m : ℕ) : (ι → EbitAnc e m) → ℂ :=
  fun a =>
    if (∀ p, (a p).2 = 0) ∧ (∀ k p, p ≠ (pr k).1 → p ≠ (pr k).2 → (a p).1 k = 0) ∧
        (∀ k, (a (pr k).1).1 k = (a (pr k).2).1 k)
    then ((Real.sqrt 2 : ℂ)⁻¹) ^ e else 0

/-- The initial auxiliary state of `e` shared ebits (between the parties `pr k`) and `m` work
qubits per party: the pure state `|ψ⟩⟨ψ|` of `ebitVec pr m`, a product of `e` maximally
entangled states `(|00⟩ + |11⟩)/√2` with all work qubits in `|0⟩`. -/
noncomputable def ebitState {ι : Type} [Fintype ι] [DecidableEq ι] {e : ℕ} (pr : Fin e → ι × ι)
    (m : ℕ) : Matrix (ι → EbitAnc e m) (ι → EbitAnc e m) ℂ :=
  vecMulVec (ebitVec pr m) (star (ebitVec pr m))

end EisertEntQIT.NonlocalGates


