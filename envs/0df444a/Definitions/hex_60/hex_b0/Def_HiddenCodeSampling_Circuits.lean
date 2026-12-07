-- Prove2me | Definitions.hex_60.hex_b0.Def_HiddenCodeSampling_Circuits
-- name    : HiddenCodeSampling_Circuits
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:16:02.304533+00:00
-- url     : https://prove2.me/theorems/60b0c3f7-0439-5a6d-a84d-b5ffc4c921a9
-- title:
--   The honest Fourier-sampling circuit and linear XOR programs
-- statement:
--   **Quantum circuits.** An $n$-qubit state is a vector of amplitudes $\psi:\mathbb F_2^n\to\mathbb C$ in the computational basis. The gates are the Hadamard gate on qubit $i$,
--
--   $$
--   (H_i\psi)(v)=\tfrac1{\sqrt2}\sum_{b\in\mathbb F_2}(-1)^{v_ib}\,\psi(v[i\mapsto b]),
--   $$
--
--   and the **phase oracle** $(U_f\psi)(v)=f(v)\psi(v)$ for a Boolean function $f:\mathbb F_2^n\to\{\pm1\}$. A circuit is a list of gates applied to $|0^n\rangle$, followed by a measurement in the computational basis; the probability of outcome $x$ is $|\psi(x)|^2$. Its cost is its number of gates and its number of **coherent queries** is its number of oracle gates.
--
--   The **honest circuit** of Section 6.1 applies $H$ to every qubit (preparing $|+\rangle^{\otimes n}$), one phase oracle $U_f$, and $H$ to every qubit, so that the final computational-basis measurement is a measurement in the $X$ basis. Running it $M$ times independently produces a batch $x_1,\dots,x_M$ with probability $\prod_i\Pr[x_i]$.
--
--   **Linear programs.** A linear program is a list of instructions $r_d\leftarrow r_d\oplus r_s$ on registers indexed by $\mathbb N$. On input $x\in\mathbb F_2^a$ the registers $0,\dots,a-1$ hold $x$ and all others hold $0$. A map $F:\mathbb F_2^a\to\mathbb F_2^\beta$ is **computed with at most $t$ operations** if some program with at most $t$ instructions and some choice of output registers produce $F(x)$ for every input $x$.
--
--   These are the cost models behind "one coherent query per sample", "polynomial time" for honest Bob and "$O(kn)$" and "$O(n^2)$" time for Alice in Sections 6.1, 6.3 and 6.4.
--
--   **Formalization Note** The paper's standard oracle $O_f|v,t\rangle=|v,t\oplus(1-f(v))/2\rangle$ with the answer qubit in $|-\rangle$ implements $U_f$ (p. 29); the answer qubit is not modelled. Outcome bit $0$ corresponds to $|+\rangle$ and $1$ to $|-\rangle$.
-- source:
--   Deshpande, Fefferman, Ghosh, Gullans, Hangleiter, Efficiently verifiable quantum advantage using error correction, arXiv:2510.05262v2, Section 6.1, p. 29 (PDF 29), Eq. (59)-(60); Section 6.3, p. 32; Appendix D.4, p. 48

import Mathlib
import Definitions.hex_fc.hex_b1.Def_HiddenCodeSampling_Basic

namespace HiddenCodeSampling

/-!
# The honest Fourier-sampling circuit and linear (XOR) programs

arXiv:2510.05262v2, Section 6.1, p. 29 (PDF 29), Eq. (59)–(60): "O_f|v, t⟩ = |v, t ⊕ (1 − f(v))/2⟩.
With the answer qubit in |−⟩, this implements the phase oracle U_f|v⟩ = f(v)|v⟩. Preparing |+⟩^{⊗n},
applying U_f, and measuring in the X basis gives an outcome x with probability p_f(x) = |f̂(x)|²";
"Each sample costs one coherent query". Section 6.3, p. 32: "Alice computes these k parities in
O(kn) time"; Appendix D.4, p. 48: "Alice computes T_X x in O(n²) time and the public decoder H^T s in
O(kn) time per sample. The MeanTest checks are also computable in polynomial time."

**Formalization Note.**
* *Quantum circuits.* An `n`-qubit state is a vector of amplitudes `𝔽₂ⁿ → ℂ` in the computational
  basis. The gates are the Hadamard gate on one qubit and the phase oracle `U_f|v⟩ = f(v)|v⟩`, which
  the paper obtains from `O_f` with the answer qubit in `|−⟩` (p. 29); the answer qubit is not
  modelled. A circuit is a list of gates applied left to right to `|0ⁿ⟩`, followed by a
  computational-basis measurement; a measurement in the `X` basis is a layer of Hadamards followed
  by a computational-basis measurement (outcome bit `0` ↔ `|+⟩`, `1` ↔ `|−⟩`). The cost of a
  circuit is its number of gates; its number of coherent queries is its number of oracle gates.
* *Linear programs.* Alice's per-sample work is `𝔽₂`-linear. A linear program is a list of
  instructions `r_d ← r_d ⊕ r_s` on registers indexed by `ℕ`; the input bits are loaded into
  registers `0, …, a−1`, every other register starts at `0`, and the outputs are read from chosen
  registers. Its cost is its number of instructions.
-/

/-- The gates of the honest circuit on `n` qubits: a Hadamard gate on one qubit, or the phase
oracle `U_f`. -/
inductive Gate (n : ℕ) : Type where
  | hadamard (i : Fin n)
  | phaseOracle

/-- An `n`-qubit state: its amplitudes in the computational basis. -/
abbrev QState (n : ℕ) := (Fin n → ZMod 2) → ℂ

/-- The action of a gate on a state, the oracle being `f : 𝔽₂ⁿ → {±1}`:
`(H_i ψ)(v) = 2^{−1/2} ∑_{b ∈ 𝔽₂} (−1)^{v_i b} ψ(v[i ↦ b])` and `(U_f ψ)(v) = f(v) ψ(v)`. -/
noncomputable def Gate.apply {n : ℕ} (f : (Fin n → ZMod 2) → ℤˣ) : Gate n → QState n → QState n
  | .hadamard i, ψ => fun v =>
      ((Real.sqrt 2)⁻¹ : ℂ) * ∑ b : ZMod 2, ((chi (v i * b) : ℝ) : ℂ) * ψ (Function.update v i b)
  | .phaseOracle, ψ => fun v => ((pm (f v) : ℝ) : ℂ) * ψ v

/-- The computational basis state `|0ⁿ⟩`. -/
def zeroState (n : ℕ) : QState n := fun v => if v = 0 then 1 else 0

/-- The state produced by running the gates of `c` in order on `|0ⁿ⟩` with oracle `f`. -/
noncomputable def runCircuit {n : ℕ} (f : (Fin n → ZMod 2) → ℤˣ) (c : List (Gate n)) : QState n :=
  c.foldl (fun ψ g => g.apply f ψ) (zeroState n)

/-- The probability of the measurement outcome `x` when the final state of `c` is measured in the
computational basis. -/
noncomputable def outProb {n : ℕ} (f : (Fin n → ZMod 2) → ℤˣ) (c : List (Gate n))
    (x : Fin n → ZMod 2) : ℝ :=
  Complex.normSq (runCircuit f c x)

/-- Whether a gate is an oracle call. -/
def Gate.isOracle {n : ℕ} : Gate n → Bool
  | .hadamard _ => false
  | .phaseOracle => true

/-- The number of coherent oracle queries of a circuit. -/
def oracleCalls {n : ℕ} (c : List (Gate n)) : ℕ := c.countP Gate.isOracle

/-- The honest Fourier-sampling circuit (Eq. (59)–(60), p. 29): Hadamards on all qubits (preparing
`|+⟩^{⊗n}`), one phase-oracle query `U_f`, and Hadamards on all qubits (turning the final
computational-basis measurement into a measurement in the `X` basis). -/
def honestCircuit (n : ℕ) : List (Gate n) :=
  (List.finRange n).map Gate.hadamard ++ [Gate.phaseOracle] ++ (List.finRange n).map Gate.hadamard

/-- The probability that `M` independent runs of the honest circuit with oracle `f` produce the
batch `xs = (x_1, …, x_M)`. -/
noncomputable def honestBatchProb {n M : ℕ} (f : (Fin n → ZMod 2) → ℤˣ) (xs : Fin M → Fin n → ZMod 2) :
    ℝ :=
  ∏ i, outProb f (honestCircuit n) (xs i)

/-- A linear program: a list of instructions `(d, s)`, each performing `r_d ← r_d ⊕ r_s`. -/
abbrev LinProg := List (ℕ × ℕ)

/-- The register contents after running a linear program from the register contents `r`. -/
def LinProg.exec (P : LinProg) (r : ℕ → ZMod 2) : ℕ → ZMod 2 :=
  P.foldl (fun r ds => Function.update r ds.1 (r ds.1 + r ds.2)) r

/-- The initial registers for the input `x ∈ 𝔽₂^a`: `x` in registers `0, …, a−1`, zeros elsewhere. -/
def loadInput {a : ℕ} (x : Fin a → ZMod 2) : ℕ → ZMod 2 :=
  fun j => if h : j < a then x ⟨j, h⟩ else 0

/-- The map `F : 𝔽₂^a → (β → 𝔽₂)` is computed by a linear program with at most `t` instructions:
some program `P` with `|P| ≤ t` and some choice `out` of output registers satisfy
`F(x)_j = (P run on x)_{out j}` for every input `x` and every output index `j`. -/
def LinComputable {a : ℕ} {β : Type} (F : (Fin a → ZMod 2) → β → ZMod 2) (t : ℕ) : Prop :=
  ∃ (P : LinProg) (out : β → ℕ), P.length ≤ t ∧ ∀ x j, P.exec (loadInput x) (out j) = F x j

end HiddenCodeSampling


