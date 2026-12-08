-- Prove2me | Definitions.hex_9e.hex_4c.Def_NoisyStorageOT_Depolarizing
-- name    : NoisyStorageOT_Depolarizing
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:36:59.980926+00:00
-- url     : https://prove2.me/theorems/9e4ca706-0d43-559d-8e12-2e592178ae3f
-- title:
--   Depolarizing storage attacks $S=\mathcal N\circ P$ with $\mathcal N(\rho)=r\rho+(1-r)I/2$
-- statement:
--   Let $r\in[0,1]$.
--
--   1. **Depolarizing channel (p. 4).** $\mathcal N_r(A)=rA+(1-r)\mathrm{Tr}(A)\,I/2$ on qubit operators. For a state this is $r\rho+(1-r)I/2$.
--   2. **Instrument.** $P$ is "any noiseless quantum operation from one qubit to one qubit that generates some classical output". It is a family of Kraus operators $A_{k,j}$ ($k$ in a finite outcome set $K$, $j$ in a finite set) with $\sum_{k,j}A_{k,j}^\dagger A_{k,j}=I$. The branch for outcome $k$ is $\Phi_k(\rho)=\sum_jA_{k,j}\rho A_{k,j}^\dagger$.
--   3. **Attack.** $(\mathcal N_r\circ P)(\rho)=\sum_k|k\rangle\langle k|\otimes\mathcal N_r(\Phi_k(\rho))$: Bob keeps the classical outcome and the depolarized qubit.
--   4. Theorem 2 maximizes over the set $\{\Delta(\mathcal N_r\circ P): P\text{ an instrument}\}$.
--
--   **Formalization Note.** Instruments with finitely many outcomes in Kraus form are the quantum operations with classical output of p. 4. Partial measurements, unitaries and full measurements are special cases.
-- source:
--   Wehner, Schaffner, Terhal, Cryptography from Noisy Storage, arXiv:0711.2895v3, Sec. II.B, p. 4

import Mathlib
import Definitions.hex_2c.hex_c5.Def_NoisyStorageOT_CQ
import Definitions.hex_40.hex_39.Def_NoisyStorageOT_BB84

/-!
# Depolarizing storage attacks `S = N ∘ P`

Wehner, Schaffner, Terhal, *Cryptography from Noisy Storage*, arXiv:0711.2895v3, Sec. II.B, p. 4:

"To model this noise we let `S_i = N ∘ P_i`, where `P_i` is any noiseless quantum operation of
Bob's choosing from one qubit to one qubit that generates some classical output. For example,
`P_i` could be a partial measurement providing Bob with some classical information and a slightly
disturbed quantum state, or just a unitary operation. Let `N(ρ) := rρ + (1 − r) I/2` be the fixed
depolarizing 'quantum storage' channel that Bob cannot influence."

Encoding. `P` is a quantum instrument with a finite outcome set `K`: for each outcome `k` a
completely positive map `Φ_k(ρ) = ∑_j A_{k,j} ρ A_{k,j}†` on qubit operators, with
`∑_{k,j} A_{k,j}† A_{k,j} = I` (so `∑_k Φ_k` is trace preserving). The output of `N ∘ P` is the
classical outcome together with the depolarized qubit, `(N ∘ P)(ρ) = ∑_k |k⟩⟨k| ⊗ N(Φ_k(ρ))`.
`N` is extended linearly: `N(A) = rA + (1 − r) Tr(A) I/2`. The noise parameter is `r ∈ [0,1]`
(a hypothesis of each statement).
-/

open Matrix
open scoped Kronecker ComplexOrder

namespace NoisyStorageOT

/-- The depolarizing channel `N_r(A) = r A + (1 − r) Tr(A) I/2` on qubit operators. -/
noncomputable def depol (r : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (r : ℂ) • A + ((1 - r : ℝ) : ℂ) • ((A.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ))

/-- A qubit-to-qubit instrument with outcomes `K`, given by Kraus operators `A k j`:
`∑_{k,j} A_{k,j}† A_{k,j} = I`. -/
def IsInstrument {K J : Type} [Fintype K] [Fintype J]
    (A : K → J → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∑ k, ∑ j, (A k j)ᴴ * A k j = 1

/-- The branch `Φ_k(ρ) = ∑_j A_{k,j} ρ A_{k,j}†` of the instrument for outcome `k`. -/
def instrBranch {K J : Type} [Fintype J] (A : K → J → Matrix (Fin 2) (Fin 2) ℂ) (k : K)
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ j, A k j * ρ * (A k j)ᴴ

/-- The depolarizing storage attack `S = N_r ∘ P`: `ρ ↦ ∑_k |k⟩⟨k| ⊗ N_r(Φ_k(ρ))`. -/
noncomputable def depolAttack (r : ℝ) {K J : Type} [Fintype K] [DecidableEq K] [Fintype J]
    (A : K → J → Matrix (Fin 2) (Fin 2) ℂ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (K × Fin 2) (K × Fin 2) ℂ :=
  ∑ k, cproj k ⊗ₖ depol r (instrBranch A k ρ)

/-- The set `{Δ(N_r ∘ P) : P a qubit-to-qubit instrument with finitely many outcomes}` over which
Theorem 2 maximizes. -/
def depolDeltaValues (r : ℝ) : Set ℝ :=
  {v | ∃ (K J : Type) (_ : Fintype K) (_ : DecidableEq K) (_ : Fintype J)
      (A : K → J → Matrix (Fin 2) (Fin 2) ℂ), IsInstrument A ∧ v = DeltaMap (depolAttack r A)}

end NoisyStorageOT


