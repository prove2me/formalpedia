-- Prove2me | Definitions.hex_9a.hex_53.Def_SmoothVDCP_Circuits
-- name    : SmoothVDCP_Circuits
-- status  : Definition
-- author  : @agupte
-- created : 2026-12-12T06:44:23.390099+00:00
-- url     : https://prove2.me/theorems/9a534d88-cdac-59d4-8729-c1c15d8611a5
-- title:
--   Quantum circuits that consume vector DCP samples
-- statement:
--   This file defines the computational model for the main result: uniformly generated quantum circuits over the gate set $\{H,T,\mathrm{CNOT}\}$ that consume independent vector dihedral coset samples.
--
--   **Samples.** Fix $n$, $q\ge2$ and a secret $\mathbf s\in\mathbb Z_q^n$, and let $b=\lceil\log_2 q\rceil$. One vector DCP sample is
--   $$\frac1{\sqrt2}\bigl(|0\rangle|\mathbf x\rangle+|1\rangle|\mathbf x+\mathbf s\rangle\bigr),\qquad \mathbf x\text{ uniform in }\mathbb Z_q^n\text{ and unknown},$$
--   so the algorithm holds the mixed state $\rho_{\mathbf s}=q^{-n}\sum_{\mathbf x}|\psi_{\mathbf x,\mathbf s}\rangle\langle\psi_{\mathbf x,\mathbf s}|$. It occupies $w=1+nb$ qubits: one control qubit, then each entry $x_k$ written little-endian in $b$ qubits.
--
--   **Circuits.** A circuit consumes $m$ samples and $a$ ancilla qubits in state $|0\rangle$, on $m w+a$ wires (sample $j$ on wires $jw,\dots,jw+w-1$, then the ancillas). It applies a list of gates $H$, $T=\mathrm{diag}(1,e^{i\pi/4})$ and $\mathrm{CNOT}$ in order, so the final state is $U\rho_{\mathbf s}^{\otimes m}\otimes|0^a\rangle\langle0^a|U^\dagger$. It then measures all wires in the computational basis. The output entry $k$ is the number written little-endian on wires $mw+kb,\dots,mw+kb+b-1$, reduced modulo $q$; wires beyond the circuit read $0$. The **success probability** on secret $\mathbf s$ is the probability that the output equals $\mathbf s$.
--
--   **Costs.** The **sample complexity** is $m$; the **size** (running time) is the number of wires plus the number of gates.
--
--   **Uniformity.** Circuits have a binary description (numbers of samples and ancillas, then each gate with a two-bit tag and its wire indices in binary). A family $(n,q,t)\mapsto F(n,q,t)$ is **uniform** if one polynomial-time Turing machine maps $n,q,t$ in unary, followed by any number $L$ of padding ones with $L$ at least the description length of $F(n,q,t)$, to that description. So circuits are generated in time polynomial in $n+q+t$ and their own size.
--
--   Finally, $q$ is **$B$-smooth** if every prime factor of $q$ is at most $B$.
--
--   **Formalization Note** Intermediate measurements and classical post-processing are absorbed into the unitary by the usual deferred-measurement and reversible-computation arguments, so circuit size is the running time up to polynomial factors. Counting wires in the size prevents buying generation time with idle ancillas.
-- source:
--   A. Gupte, A Quasipolynomial Quantum Algorithm for the Vector Dihedral Coset Problem with Smooth Modulus, arXiv:2611.18857v1 (13 Nov 2026), https://arxiv.org/abs/2611.18857v1, §1 (vector DCP samples), Definition 3.2, §4.5 (Algorithm 4.15, Corollary 4.18)

import Mathlib
import Definitions.hex_a5.hex_0c.Def_SmoothVDCP_Computation

/-!
# Quantum circuits that consume vector DCP samples

The computational model for the main result (Corollary 4.18 / Informal Theorem 1.1) of
A. Gupte, *A Quasipolynomial Quantum Algorithm for the Vector Dihedral Coset Problem with
Smooth Modulus*, arXiv:2611.18857v1 (2026).

**Samples.** For a modulus `q ≥ 2`, a dimension `n` and a secret `s ∈ ℤ_q^n`, one vector DCP
sample is the state `(|0⟩|x⟩ + |1⟩|x + s⟩)/√2` with `x` uniform in `ℤ_q^n` and unknown
(Section 1, Definition 3.2). Since `x` is unknown, the sample is the mixed state
`ρ_s = q^{-n} ∑_x |ψ_{x,s}⟩⟨ψ_{x,s}|`. It occupies `sampleWidth n q = 1 + n·b` qubits,
`b = ⌈log₂ q⌉`: one control qubit, then the `n` entries of the vector, entry `k` in qubits
`1 + k·b, …, 1 + k·b + b - 1`, little-endian binary of its representative in `{0,…,q-1}`.

**Circuits.** A circuit consumes `m` samples and `a` ancilla qubits. Its wires are numbered
`0, …, m·w + a - 1` (`w = sampleWidth n q`): sample `j` occupies wires `j·w, …, j·w + w - 1`,
the ancillas (initialised to `|0⟩`) follow. It applies a list of gates from the universal gate
set `{H, T, CNOT}`, then measures every wire in the computational basis. The output is read
from the first `n·b` ancilla wires: entry `k` is the residue modulo `q` of the little-endian
number on wires `m·w + k·b, …, m·w + k·b + b - 1` (a wire index beyond the circuit reads `0`).

**Costs.** The *sample complexity* is `m`. The *running time* is the circuit size: the number of
wires plus the number of gates.

**Uniformity.** A family `n, q, t ↦ circuit` is uniform if one polynomial-time Turing machine,
given `n`, `q`, `t` in unary and a padding of at least the length of the circuit's binary
description, outputs that description. So the circuit is generated classically in time
polynomial in `n + q + t` plus its own size.
-/

namespace SmoothVDCP

open scoped BigOperators ComplexConjugate Matrix

/-! ### Gates -/

/-- The gates of the universal gate set `{H, T, CNOT}` on `N` wires: Hadamard on wire `i`, the
`T = diag(1, e^{iπ/4})` gate on wire `i`, and CNOT with control `c` and distinct target `t`. -/
inductive Gate (N : ℕ) where
  | H (i : Fin N)
  | T (i : Fin N)
  | CNOT (c t : Fin N) (h : c ≠ t)

open Classical in
/-- The unitary matrix of a gate on `N` qubits, indexed by computational basis states
`Fin N → Bool`; entry `(x, y)` is `⟨x| U |y⟩`.
* `H i`: `⟨x|H_i|y⟩ = (-1)^{x_i y_i}/√2` if `x` and `y` agree off wire `i`, else `0`.
* `T i`: diagonal, `e^{iπ/4}` on basis states with wire `i` equal to `1`, else `1`.
* `CNOT c t`: the permutation `|y⟩ ↦ |y'⟩`, `y'` equal to `y` with wire `t` flipped iff
  wire `c` of `y` is `1`. -/
noncomputable def Gate.matrix {N : ℕ} : Gate N → Matrix (Fin N → Bool) (Fin N → Bool) ℂ
  | .H i => fun x y =>
      if (∀ j, j ≠ i → x j = y j) then
        (if x i = true ∧ y i = true then -(1 / Real.sqrt 2 : ℂ) else (1 / Real.sqrt 2 : ℂ))
      else 0
  | .T i => fun x y =>
      if x = y then (if x i = true then Complex.exp (Real.pi / 4 * Complex.I) else 1) else 0
  | .CNOT c t _ => fun x y =>
      if x = Function.update y t (xor (y t) (y c)) then 1 else 0

/-- The unitary of a gate list, applied in list order: `[g₁, …, g_k] ↦ U_{g_k} ⋯ U_{g₁}`. -/
noncomputable def circuitMatrix {N : ℕ} (gs : List (Gate N)) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  gs.foldl (fun U g => g.matrix * U) 1

/-! ### Registers and the sample state -/

/-- Number of bits used for one entry of `ℤ_q`: `b = ⌈log₂ q⌉`, the least `b` with `q ≤ 2^b`. -/
def bitWidth (q : ℕ) : ℕ := Nat.clog 2 q

/-- Number of qubits of one vector DCP sample over `ℤ_q^n`: `1 + n·⌈log₂ q⌉`. -/
def sampleWidth (n q : ℕ) : ℕ := 1 + n * bitWidth q

/-- The bit on wire `i` of a basis state, or `false` if `i` is not a wire. -/
def bitAt {N : ℕ} (z : Fin N → Bool) (i : ℕ) : Bool :=
  if h : i < N then z ⟨i, h⟩ else false

/-- The number written little-endian on the `b` wires `o, o+1, …, o+b-1`:
`∑_{j<b} [wire o+j is 1] 2^j`. -/
def regNat {N : ℕ} (z : Fin N → Bool) (o b : ℕ) : ℕ :=
  ∑ j ∈ Finset.range b, if bitAt z (o + j) then 2 ^ j else 0

/-- A basis state `z` of one sample register (`sampleWidth n q` qubits) encodes the pair
`(c, x) ∈ {0,1} × ℤ_q^n`: wire `0` holds `c`, and for each `k < n` the wires
`1 + k·b, …, 1 + k·b + b - 1` hold `x_k.val` in little-endian binary. -/
def EncodesPair (n q : ℕ) (z : Fin (sampleWidth n q) → Bool) (c : Bool) (x : Fin n → ZMod q) :
    Prop :=
  bitAt z 0 = c ∧ ∀ k : Fin n, regNat z (1 + k.val * bitWidth q) (bitWidth q) = (x k).val

open Classical in
/-- The amplitude of the basis state `z` in the pure sample
`|ψ_{x,s}⟩ = (|0⟩|x⟩ + |1⟩|x + s⟩)/√2`. -/
noncomputable def sampleAmp (n q : ℕ) (s x : Fin n → ZMod q) (z : Fin (sampleWidth n q) → Bool) :
    ℂ :=
  (1 / Real.sqrt 2 : ℂ) *
    ((if EncodesPair n q z false x then 1 else 0) + (if EncodesPair n q z true (x + s) then 1 else 0))

/-- The density matrix of one vector DCP sample with secret `s ∈ ℤ_q^n`, averaged over the unknown
uniform offset `x ∈ ℤ_q^n`: `ρ_s = q^{-n} ∑_x |ψ_{x,s}⟩⟨ψ_{x,s}|`. -/
noncomputable def sampleDensity (n q : ℕ) [NeZero q] (s : Fin n → ZMod q) :
    Matrix (Fin (sampleWidth n q) → Bool) (Fin (sampleWidth n q) → Bool) ℂ :=
  fun z z' => (1 / (q : ℂ) ^ n) * ∑ x : Fin n → ZMod q, sampleAmp n q s x z * conj (sampleAmp n q s x z')

/-! ### Circuits -/

/-- A circuit for the vector DCP over `ℤ_q^n`: it consumes `samples` sample registers, uses
`ancillas` ancilla qubits initialised to `|0⟩`, and applies `gates` on the
`samples · sampleWidth n q + ancillas` wires. -/
structure DCPCircuit (n q : ℕ) where
  /-- number `m` of vector DCP samples consumed -/
  samples : ℕ
  /-- number of ancilla qubits, initialised to `|0⟩` -/
  ancillas : ℕ
  /-- the gates, applied in list order -/
  gates : List (Gate (samples * sampleWidth n q + ancillas))

namespace DCPCircuit

variable {n q : ℕ}

/-- Total number of wires `m · sampleWidth n q + a`. -/
abbrev wires (C : DCPCircuit n q) : ℕ := C.samples * sampleWidth n q + C.ancillas

/-- The size (running time) of a circuit: number of wires plus number of gates. -/
def size (C : DCPCircuit n q) : ℕ := C.wires + C.gates.length

/-- The restriction of a basis state of the whole circuit to the register of sample `j`
(wires `j·w, …, j·w + w - 1`). -/
def block (C : DCPCircuit n q) (u : Fin C.wires → Bool) (j : ℕ) : Fin (sampleWidth n q) → Bool :=
  fun i => bitAt u (j * sampleWidth n q + i.val)

open Classical in
/-- The initial density matrix of the circuit on secret `s`:
`ρ_s^{⊗ m} ⊗ |0^a⟩⟨0^a|`, sample `j` on its block of wires and the ancillas in `|0⟩`. -/
noncomputable def initialState [NeZero q] (C : DCPCircuit n q) (s : Fin n → ZMod q) :
    Matrix (Fin C.wires → Bool) (Fin C.wires → Bool) ℂ :=
  fun u v =>
    (∏ j ∈ Finset.range C.samples, sampleDensity n q s (C.block u j) (C.block v j)) *
      (if (∀ i : Fin C.wires, C.samples * sampleWidth n q ≤ i.val → u i = false) ∧
          (∀ i : Fin C.wires, C.samples * sampleWidth n q ≤ i.val → v i = false) then 1 else 0)

/-- The final density matrix `U ρ U^†` after the gates. -/
noncomputable def finalState [NeZero q] (C : DCPCircuit n q) (s : Fin n → ZMod q) :
    Matrix (Fin C.wires → Bool) (Fin C.wires → Bool) ℂ :=
  circuitMatrix C.gates * C.initialState s * (circuitMatrix C.gates)ᴴ

/-- The output read from a measured basis state `u`: entry `k` is the residue modulo `q` of the
little-endian number on wires `m·w + k·b, …, m·w + k·b + b - 1`. -/
def output (C : DCPCircuit n q) (u : Fin C.wires → Bool) : Fin n → ZMod q :=
  fun k => (regNat u (C.samples * sampleWidth n q + k.val * bitWidth q) (bitWidth q) : ZMod q)

open Classical in
/-- The probability that the circuit, run on `m` samples with secret `s`, outputs exactly `s`
after measuring all wires in the computational basis (Born rule). -/
noncomputable def successProb [NeZero q] (C : DCPCircuit n q) (s : Fin n → ZMod q) : ℝ :=
  ∑ u : Fin C.wires → Bool, if C.output u = s then (C.finalState s u u).re else 0

end DCPCircuit

/-! ### Uniform generation -/

/-- Binary description of a gate: a two-bit tag, then the wire indices in self-delimiting
binary. -/
def Gate.bits {N : ℕ} : Gate N → List Bool
  | .H i => [false, false] ++ natBits i.val
  | .T i => [false, true] ++ natBits i.val
  | .CNOT c t _ => [true, false] ++ natBits c.val ++ natBits t.val

/-- Binary description of a circuit: the number of samples and of ancillas in self-delimiting
binary, then the gates in order. -/
def DCPCircuit.bits {n q : ℕ} (C : DCPCircuit n q) : List Bool :=
  natBits C.samples ++ natBits C.ancillas ++ C.gates.flatMap Gate.bits

/-- The input of the circuit generator: `n`, `q`, `t` in unary, then `L` padding ones. -/
def generatorInput (n q t L : ℕ) : List Bool :=
  unaryBits n ++ unaryBits q ++ unaryBits t ++ List.replicate L true

/-- A family of circuits `F n q t` is uniform: a single polynomial-time Turing machine `gen`
maps `(n, q, t)` in unary, padded with any number `L` of ones that is at least the length of
the description of `F n q t`, to that description. Equivalently, `F n q t` is generated in time
polynomial in `n + q + t` and its own description length. -/
def IsUniformFamily (F : (n q t : ℕ) → DCPCircuit n q) : Prop :=
  ∃ gen : List Bool → List Bool, PolyTimeBits gen ∧
    ∀ n q t L : ℕ, (F n q t).bits.length ≤ L → gen (generatorInput n q t L) = (F n q t).bits

/-- A natural number `q` is `B`-smooth: every prime factor of `q` is at most `B`. -/
def IsSmooth (B q : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ q → p ≤ B

end SmoothVDCP


