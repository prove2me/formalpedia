-- Prove2me | Definitions.hex_2a.hex_9d.Def_SmoothVDCP_SampleFamily
-- name    : SmoothVDCP_SampleFamily
-- status  : Definition
-- author  : @agupte
-- created : 2026-12-12T22:34:18.050957+00:00
-- url     : https://prove2.me/theorems/2a9dae18-c010-5bc1-9f8d-b45f3ea130b1
-- title:
--   Sample-access circuit families on the shared $\{H,S,T,X,\mathrm{CNOT}\}$ circuit layer
-- statement:
--   This definition states the computational model of the main result on the platform's shared circuit layer `QAlgorithms_Defs_Complexity`, adding only **sample access**.
--
--   **Circuits.** A family $F$ assigns to every $(n,q,t)$ a number $m$ of samples, a number $a$ of ancillas and a list of instructions from $\{H,S,T,X,\mathrm{CNOT}\}$ on $N=m\,w+a$ wires, where $w=1+n\lceil\log_2q\rceil$. The instructions are executed in list order on state vectors by the shared executor `runLayer`.
--
--   **Samples.** Sample register $j$ (wires $jw,\dots,jw+w-1$) holds
--   $$\frac1{\sqrt2}\bigl(|0\rangle|\mathbf x_j\rangle+|1\rangle|\mathbf x_j+\mathbf s\rangle\bigr),$$
--   with the layout of `SmoothVDCP_Circuits`; the ancillas start in $|0\rangle$. The offsets $\mathbf x_0,\dots,\mathbf x_{m-1}$ are independent, uniform in $\mathbb Z_q^n$ and unknown.
--
--   **Success probability.** After the circuit, all wires are measured in the computational basis. The output entry $k$ is the number written little-endian on wires $mw+kb,\dots,mw+kb+b-1$ ($b=\lceil\log_2q\rceil$), reduced mod $q$. The success probability on secret $\mathbf s$ is the probability that the output equals $\mathbf s$, averaged over the $q^{nm}$ offset tuples; equivalently, the Born probability on the mixed input $\rho_{\mathbf s}^{\otimes m}\otimes|0^a\rangle\langle0^a|$.
--
--   **Costs.** The sample complexity is $m$; the size (running time) is the number of wires plus the number of instructions.
--
--   **Uniformity.** The description of the circuit at $(n,q,t)$ is $m$ and $a$ in unary followed by the instruction list in the shared encoding `encLayer`. The family is uniform if one polynomial-time computable function (shared `PolyTimeComputable`, Mathlib Turing machines) maps $n,q,t$ (unary) followed by $L$ padding ones, for every $L$ at least the description length, to that description.
--
--   **Formalization Note** Using the shared instruction syntax, executor and encodings lets results proved on this layer (for example uniform Clifford+T quantum Fourier transforms over $\mathbb Z_N$) be imported directly. Counting wires in the size and padding by the description length prevents buying generation time with idle wires.
-- source:
--   A. Gupte, A Quasipolynomial Quantum Algorithm for the Vector Dihedral Coset Problem with Smooth Modulus, arXiv:2611.18857v1 (13 Nov 2026), https://arxiv.org/abs/2611.18857v1, §1 (vector DCP samples), Definition 3.2, §4.5 (Algorithm 4.15, Corollary 4.18); circuit layer: QAlgorithms_Defs_Complexity (Instr, runLayer, encLayer, PolyTimeComputable)

import Mathlib
import Definitions.hex_2a.hex_7f.Def_QAlgorithms_Defs_Complexity
import Definitions.hex_9a.hex_53.Def_SmoothVDCP_Circuits

/-!
# Sample-access circuit families on the shared `QAlgorithms` circuit layer

The computational model for the main result (Corollary 4.18 / Informal Theorem 1.1) of
A. Gupte, *A Quasipolynomial Quantum Algorithm for the Vector Dihedral Coset Problem with
Smooth Modulus*, arXiv:2611.18857v1 (2026), stated on the platform's shared circuit layer
`QAlgorithms.Complexity`:

* circuits are instruction lists `List (Instr N)` over `{H, S, T, X, CNOT}`, run on state vectors
  by the shared executor `runLayer` (instructions applied in list order);
* uniformity uses the shared `PolyTimeComputable` (Mathlib's `Turing.FinTM2` machines) and the
  shared encoders `encNat`, `encLayer`, `unary`.

The only addition is **sample access**: a circuit consumes `m` registers, each holding one vector
DCP sample `(|0⟩|x⟩ + |1⟩|x + s⟩)/√2` with its own uniformly random, unknown offset `x`. Sample
registers, their layout and the output decoding are those of `SmoothVDCP_Circuits` (`sampleAmp`,
`sampleWidth`, `bitWidth`, `bitAt`, `regNat`). Since the offsets are unknown, the success
probability is the Born probability averaged over all offset tuples, which equals the Born
probability on the mixed input `ρ_s^{⊗m} ⊗ |0^a⟩⟨0^a|`.
-/

namespace SmoothVDCP

open QAlgorithms.Complexity

/-- A family of `{H, S, T, X, CNOT}` circuits for the vector DCP, indexed by the dimension `n`,
the modulus `q` and an accuracy parameter `t`. At `(n, q, t)` the circuit consumes
`samples n q t` sample registers (each `sampleWidth n q` wires) followed by `anc n q t` ancilla
wires initialised to `|0⟩`, and applies the instruction list `circ n q t`. -/
structure SampleFamily where
  /-- number `m` of vector DCP samples consumed at `(n, q, t)` -/
  samples : ℕ → ℕ → ℕ → ℕ
  /-- number of ancilla wires at `(n, q, t)`, initialised to `|0⟩` -/
  anc : ℕ → ℕ → ℕ → ℕ
  /-- the instruction list at `(n, q, t)`, applied in list order -/
  circ : (n q t : ℕ) → List (Instr (samples n q t * sampleWidth n q + anc n q t))

namespace SampleFamily

variable (F : SampleFamily)

/-- Total number of wires `m · sampleWidth n q + a` at `(n, q, t)`. -/
abbrev wires (n q t : ℕ) : ℕ := F.samples n q t * sampleWidth n q + F.anc n q t

/-- The size (running time) at `(n, q, t)`: number of wires plus number of instructions. -/
def size (n q t : ℕ) : ℕ := F.wires n q t + (F.circ n q t).length

open Classical in
/-- The input state vector at `(n, q, t)` on secret `s`, for the offset tuple
`X = (x_0, …, x_{m-1})`: sample `j` on wires `j·w, …, j·w + w - 1` is
`(|0⟩|x_j⟩ + |1⟩|x_j + s⟩)/√2` (amplitudes `sampleAmp`), and the ancilla wires are `|0⟩`. -/
noncomputable def inputState (n q t : ℕ) (s : Fin n → ZMod q)
    (X : Fin (F.samples n q t) → Fin n → ZMod q) : QState (F.wires n q t) :=
  fun y =>
    (∏ j : Fin (F.samples n q t),
        sampleAmp n q s (X j) (fun i => bitAt y (j.val * sampleWidth n q + i.val))) *
      (if ∀ i : Fin (F.wires n q t), F.samples n q t * sampleWidth n q ≤ i.val → y i = false
        then 1 else 0)

/-- The output read from a measured basis state `y`: entry `k` is the residue modulo `q` of the
little-endian number on wires `m·w + k·b, …, m·w + k·b + b - 1` (`b = bitWidth q`), i.e. the
first `n·b` ancilla wires; a wire index beyond the circuit reads `0`. -/
def output (n q t : ℕ) (y : Bits (F.wires n q t)) : Fin n → ZMod q :=
  fun k => (regNat y (F.samples n q t * sampleWidth n q + k.val * bitWidth q) (bitWidth q) : ZMod q)

open Classical in
/-- The probability that the circuit at `(n, q, t)` outputs exactly `s`, when run on `m`
independent vector DCP samples with secret `s` and all wires are measured in the computational
basis: the Born probability of the event `output = s`, averaged over the `q^{n m}` equally likely
offset tuples. -/
noncomputable def successProb (n q t : ℕ) [NeZero q] (s : Fin n → ZMod q) : ℝ :=
  (1 / (q : ℝ) ^ (n * F.samples n q t)) *
    ∑ X : Fin (F.samples n q t) → Fin n → ZMod q,
      ∑ y : Bits (F.wires n q t),
        if F.output n q t y = s then ‖runLayer (F.circ n q t) (F.inputState n q t s X) y‖ ^ 2
        else 0

/-- The description of the circuit at `(n, q, t)` in the shared encoding: the number of samples and
of ancillas (`encNat`, unary), then the instruction list (`encLayer`). -/
def encAt (n q t : ℕ) : Str :=
  encNat (F.samples n q t) ++ encNat (F.anc n q t) ++ encLayer (F.circ n q t)

/-- The family is uniform: one polynomial-time computable `f` (shared `PolyTimeComputable`) maps
`n, q, t` (each `encNat`) followed by `L` ones, for any `L` at least the description length, to
the description `encAt n q t`. So the circuit is generated in time polynomial in `n + q + t` and
its own description length. -/
def Uniform : Prop :=
  ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ n q t L : ℕ, (F.encAt n q t).length ≤ L →
      f (encNat n ++ encNat q ++ encNat t ++ unary L) = F.encAt n q t

end SampleFamily

end SmoothVDCP


