-- Prove2me | Definitions.hex_20.hex_db.Def_MixedTomoReduction_Circuits
-- name    : MixedTomoReduction_Circuits
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:40:17.485557+00:00
-- url     : https://prove2.me/theorems/20dbad0f-07a9-5b9f-bbb4-feb9df6045e2
-- title:
--   Gate-count model: measured circuits with classical post-processing, diamond distance, generated circuits
-- statement:
--   The paper measures running time as "the number of one- and two-qubit gates used by the algorithm, including classical post-processing", with $\mathbb C^d$ stored on $\lceil\log_2 d\rceil$ qubits (footnote 2, p. 4). It fixes neither a gate set nor the precision of classical outputs; this module fixes one concrete model.
--
--   1. A **fixed discrete gate set** is a finite set of unitary one- and two-qubit gates. Circuits, gate application and Boolean (AND/OR/NOT) circuits are the published `QAlgorithms` definitions.
--   2. A copy of $\mathbb C^d$ is stored on $\lceil\log_2 d\rceil$ qubits by the binary digits of the basis index; $n$ copies occupy $n\lceil\log_2 d\rceil$ qubits, copy $i$ in the $i$-th block.
--   3. A **measured algorithm** on $n$ copies: $|0\rangle$ ancillas, a unitary circuit over the gate set, a measurement of every qubit in the computational basis, and a Boolean circuit computing the output bits from the measured bits. Its **size** is the number of quantum gates plus the number of Boolean gates. It performs **independent measurements across the copies** if the ancillas can be assigned to copies so that every gate acts inside one copy's block.
--   4. An output vector of $\mathbb C^D$ is written in **signed fixed point** ($w$ magnitude bits and $p$ fractional bits for each real and imaginary part); `normalizedPure v` $=|v\rangle\langle v|/\langle v|v\rangle$.
--   5. A **channel circuit** from $n$ copies of $\mathbb C^d$ to $n$ copies of $\mathbb C^d\otimes\mathbb C^r\cong\mathbb C^{dr}$: ancillas in $|0\rangle$, a unitary circuit, output on the first $n\lceil\log_2(dr)\rceil$ wires (the rest traced out). Two superoperators are **$\delta$-close in diamond distance** if $\|((\Phi-\Psi)\otimes\mathrm{id})(X)\|_1\le\delta$ for every $X$ with $\|X\|_1\le1$ on the input space tensored with a copy of itself.
--   6. A **generated circuit** (Theorem 4.2): $L$ slots, each a gate index and two wire indices in binary, read from a bit string; an invalid slot is the identity. `uniformBits s` is the uniform distribution on $s$ random bits.
--
--   **Formalization Note** Intermediate measurements and classically controlled gates are deferred to the final measurement (the deferred measurement principle), so the model loses no generality for the algorithms of the paper. The trace norm is $\operatorname{tr}\sqrt{X^\dagger X}$. Matrices carry the product σ-algebra of their entries.
-- source:
--   Pelecanos, Spilecki, Tang, Wright, Mixed state tomography reduces to pure state tomography, arXiv:2511.15806v1, p. 3 (Theorem 1.1, diamond distance), p. 4 (footnote 2), p. 24 (Theorem 4.2, Section 4 qubit representation)

import Mathlib
import Definitions.hex_d2.hex_e1.Def_MixedTomoReduction_Estimators
import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit
import Definitions.hex_ae.hex_fb.Def_QAlgorithms_Defs_Classical

/-!
# Gate-count model for the efficiency clauses

Pelecanos, Spilecki, Tang, Wright, arXiv:2511.15806v1, footnote 2 (p. 4): "we imagine that the
Hilbert space `ℂᵈ` is being represented on a system of `⌈log₂ d⌉` qubits on a quantum computer.
So, running time refers to the number of one- and two-qubit gates used by the algorithm, including
classical post-processing." Theorem 1.1 (p. 3): implementation "to `δ` error in diamond distance";
Theorem 4.2 (p. 24): circuits "from a fixed discrete gate set" and "classical processing".

The paper fixes neither the gate set nor the precision of the classical output. The model here:
* a gate set is a finite set of unitary one- and two-qubit gates (`QAlgorithms.Gate`);
* a qudit `ℂᵈ` is stored on `⌈log₂ d⌉ = Nat.clog 2 d` qubits by the binary digits of the basis
  index; `n` copies occupy `n·⌈log₂ d⌉` qubits, copy `i` first;
* a measured algorithm is a unitary circuit on the input qubits and `|0⟩` ancillas, a measurement
  of every qubit in the computational basis (intermediate measurements and classical control are
  deferred to the end, as usual), and a Boolean circuit of AND/OR/NOT gates
  (`QAlgorithms.BoolCircuit`) computing the output bits; its size is the number of quantum gates
  plus the number of Boolean gates;
* an output vector `v ∈ ℂ^D` is written in signed fixed point, `w` magnitude bits and `p`
  fractional bits per real and imaginary part.
-/

noncomputable section

namespace MixedTomoReduction

open Matrix MeasureTheory MixedCloning.Optimal QAlgorithms
open scoped Matrix ComplexConjugate ComplexOrder

/-! ### Gate sets and qubit encodings -/

/-- A fixed discrete gate set: finitely many unitary gates, each on one or two qubits. -/
def IsFiniteQubitGateSet (S : Set Gate) : Prop :=
  S.Finite ∧ ∀ g ∈ S, g.IsUnitary ∧ (g.arity = 1 ∨ g.arity = 2)

/-- `⌈log₂ d⌉`, the number of qubits holding one copy of `ℂᵈ` (footnote 2, p. 4). -/
abbrev qubitsPer (d : ℕ) : ℕ := Nat.clog 2 d

/-- The basis state `|i⟩` of `ℂᵈ` as the binary digits of `i` on `⌈log₂ d⌉` qubits. -/
def quditBits (d : ℕ) (i : Fin d) : Qubits (qubitsPer d) :=
  fun b => Nat.testBit i.val b.val

/-- The basis state `|i₁ … iₙ⟩` of `(ℂᵈ)^{⊗n}` on `n·⌈log₂ d⌉` qubits, copy `i` on the qubits
`i·⌈log₂ d⌉, …, (i+1)·⌈log₂ d⌉ − 1`. -/
def wordBits (d n : ℕ) (w : Word (Fin d) n) : Qubits (n * qubitsPer d) :=
  fun t => quditBits d (w (finProdFinEquiv.symm t).1) (finProdFinEquiv.symm t).2

/-- An operator on `(ℂᵈ)^{⊗n}` carried to `n·⌈log₂ d⌉` qubits (zero outside the code space). -/
def embedState (d n : ℕ) (σ : Op (Word (Fin d) n)) : Op (Qubits (n * qubitsPer d)) :=
  fun x y => ∑ w : Word (Fin d) n, ∑ w' : Word (Fin d) n,
    if wordBits d n w = x ∧ wordBits d n w' = y then σ w w' else 0

/-- `σ ⊗ |0^k⟩⟨0^k|` on `N + k` qubits. -/
def withAncillas {N : ℕ} (k : ℕ) (σ : Op (Qubits N)) : Op (Qubits (N + k)) :=
  fun x y => σ (fun t => x (Fin.castAdd k t)) (fun t => y (Fin.castAdd k t)) *
    if (∀ t : Fin k, x (Fin.natAdd N t) = false) ∧ (∀ t : Fin k, y (Fin.natAdd N t) = false)
    then 1 else 0

/-! ### Measured algorithms with classical post-processing -/

/-- An algorithm on `n` copies of `ℂᵈ` with `m` classical output bits, over the gate set `S`:
`anc` ancillas in `|0⟩`, a unitary circuit on all `n·⌈log₂ d⌉ + anc` qubits, a measurement of every
qubit in the computational basis, and a Boolean circuit from the measured bits to the output. -/
structure QuditAlgo (S : Set Gate) (d n m : ℕ) where
  /-- Number of ancilla qubits. -/
  anc : ℕ
  /-- The quantum circuit. -/
  circ : Circuit S (n * qubitsPer d + anc)
  /-- The classical post-processing. -/
  post : BoolCircuit (n * qubitsPer d + anc) m

namespace QuditAlgo

variable {S : Set Gate} {d n m : ℕ}

/-- The Boolean post-processing reads only wires defined before each gate. -/
def WellFormed (A : QuditAlgo S d n m) : Prop := A.post.WellFormed

/-- Running time: quantum gates plus classical gates (footnote 2, p. 4). -/
def size (A : QuditAlgo S d n m) : ℕ := A.circ.size + A.post.size

/-- The probability of the measured bit string `x` on input `σ`. -/
def measProb (A : QuditAlgo S d n m) (σ : Op (Word (Fin d) n)) (x : Qubits (n * qubitsPer d + A.anc)) :
    ℝ :=
  ((A.circ.unitary * withAncillas A.anc (embedState d n σ) * (A.circ.unitary)ᴴ) x x).re

/-- The probability that the output bits satisfy `E`, on input `σ`. -/
def prob (A : QuditAlgo S d n m) (σ : Op (Word (Fin d) n)) (E : (Fin m → Bool) → Prop) : ℝ :=
  open Classical in
  ∑ x : Qubits (n * qubitsPer d + A.anc), if E (A.post.eval x) then A.measProb σ x else 0

/-- The copy a wire belongs to: input wires belong to their copy, ancilla `k` to `blk k`. -/
def wireCopy (A : QuditAlgo S d n m) (blk : Fin A.anc → Fin n)
    (t : Fin (n * qubitsPer d + A.anc)) : Fin n :=
  if h : t.val < n * qubitsPer d then (finProdFinEquiv.symm ⟨t.val, h⟩).1
  else blk ⟨t.val - n * qubitsPer d, by have := t.isLt; omega⟩

/-- The algorithm performs independent measurements across the copies (Theorem 1.2, p. 4): the
ancillas are split among the copies and every quantum gate acts inside one copy's block, so the
measured bits of copy `i` depend on copy `i` only; the classical post-processing is arbitrary. -/
def IndependentAcrossCopies (A : QuditAlgo S d n m) : Prop :=
  ∃ blk : Fin A.anc → Fin n, ∀ g ∈ A.circ, ∀ x y : Fin g.gate.arity,
    A.wireCopy blk (g.wires x) = A.wireCopy blk (g.wires y)

end QuditAlgo

/-! ### Fixed-point output -/

/-- The natural number with binary digits `b` (least significant first). -/
def bitsToNat {k : ℕ} (b : Fin k → Bool) : ℕ := ∑ i : Fin k, if b i then 2 ^ i.val else 0

/-- A signed fixed-point real from `w + 1` bits: sign bit `0`, magnitude bits `1, …, w`, and `p`
fractional bits: `±(Σ_{t<w} bₜ₊₁ 2ᵗ)/2ᵖ`. -/
def fixedPoint (w p : ℕ) (b : Fin (w + 1) → Bool) : ℝ :=
  (if b 0 then -1 else 1) * (bitsToNat (fun t : Fin w => b t.succ) : ℝ) / 2 ^ p

/-- A vector of `ℂ^D` written on `D·2·(w+1)` bits: for each coordinate, its real then its imaginary
part in signed fixed point. -/
def decodeVec (D w p : ℕ) (y : Fin (D * (2 * (w + 1))) → Bool) : Fin D → ℂ := fun k =>
  ⟨fixedPoint w p fun t => y (finProdFinEquiv (k, finProdFinEquiv (0, t))),
   fixedPoint w p fun t => y (finProdFinEquiv (k, finProdFinEquiv (1, t)))⟩

/-- The normalized pure state `|v⟩⟨v|/⟨v|v⟩` of a nonzero vector (`0` for `v = 0`). -/
def normalizedPure {a : Type} [Fintype a] (v : a → ℂ) : Op a :=
  (((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ)⁻¹) • pure v

/-! ### Channels implemented by circuits, diamond distance -/

/-- The trace norm `‖X‖₁ = tr √(X†X)`. -/
def traceNorm {ι : Type} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) : ℝ :=
  (cfc Real.sqrt (Xᴴ * X)).trace.re

/-- `(Φ ⊗ id)(X)` for an operator `X` on `ι × ι'`, with `Φ` applied blockwise. -/
def tensorId {ι κ ι' : Type} (Φ : Superop ι κ) (X : Matrix (ι × ι') (ι × ι') ℂ) :
    Matrix (κ × ι') (κ × ι') ℂ :=
  fun y z => Φ (fun i i' => X (i, y.2) (i', z.2)) y.1 z.1

/-- `‖Φ − Ψ‖_⋄ ≤ δ`: for every operator `X` on the input space tensored with a copy of itself with
`‖X‖₁ ≤ 1`, `‖((Φ − Ψ) ⊗ id)(X)‖₁ ≤ δ`. -/
def DiamondClose {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (Φ Ψ : Superop ι κ) (δ : ℝ) : Prop :=
  ∀ X : Matrix (ι × ι) (ι × ι) ℂ, traceNorm X ≤ 1 →
    traceNorm (tensorId Φ X - tensorId Ψ X) ≤ δ

/-- A circuit implementing a channel from `n` copies of `ℂᵈ` to `n` copies of `ℂᵈ ⊗ ℂʳ`: input on
`n·⌈log₂ d⌉` qubits plus `anc` ancillas in `|0⟩`, a unitary circuit, output read on the first
`n·⌈log₂(d·r)⌉` wires (the rest traced out). -/
structure ChannelCircuit (S : Set Gate) (d r n : ℕ) where
  /-- Number of ancilla qubits. -/
  anc : ℕ
  /-- The circuit. -/
  circ : Circuit S (n * qubitsPer d + anc)
  /-- The output wires exist. -/
  out_le : n * qubitsPer (d * r) ≤ n * qubitsPer d + anc

/-- The superoperator implemented by a `ChannelCircuit`, read on the code space of
`(ℂᵈ ⊗ ℂʳ)^{⊗n} ≅ (ℂ^{dr})^{⊗n}` (`(i, j) ↦ r·i + j`). -/
def ChannelCircuit.channel {S : Set Gate} {d r n : ℕ} (C : ChannelCircuit S d r n) :
    Superop (Word (Fin d) n) (Word (Fin d × Fin r) n) := fun X =>
  let out := marginal (n * qubitsPer (d * r))
    (C.circ.unitary * withAncillas C.anc (embedState d n X) * (C.circ.unitary)ᴴ)
  fun w w' => out (wordBits (d * r) n fun t => finProdFinEquiv (w t))
    (wordBits (d * r) n fun t => finProdFinEquiv (w' t))

/-! ### Circuits generated by classical processing (Theorem 4.2) -/

/-- Bits per slot of a generated circuit over a gate set of `g` gates on `q` qubits: a gate index
and two wire indices. -/
def slotBits (g q : ℕ) : ℕ := Nat.clog 2 g + 2 * Nat.clog 2 q

/-- The operator of one slot: gate `S k` on wire `w₁` (one-qubit gate) or on wires `(w₁, w₂)`,
`w₁ ≠ w₂` (two-qubit gate), where `k, w₁, w₂` are read in binary; an invalid slot is the
identity (no gate). -/
def slotOp {g : ℕ} (S : Fin g → Gate) (q : ℕ) (b : Fin (slotBits g q) → Bool) : Op (Qubits q) :=
  let k := bitsToNat fun i : Fin (Nat.clog 2 g) => b ⟨i.val, by unfold slotBits; omega⟩
  let w₁ := bitsToNat fun i : Fin (Nat.clog 2 q) => b ⟨Nat.clog 2 g + i.val, by unfold slotBits; omega⟩
  let w₂ := bitsToNat fun i : Fin (Nat.clog 2 q) =>
    b ⟨Nat.clog 2 g + Nat.clog 2 q + i.val, by unfold slotBits; omega⟩
  if hk : k < g ∧ w₁ < q ∧ w₂ < q then
    if hv : (S ⟨k, hk.1⟩).arity = 1 ∨ ((S ⟨k, hk.1⟩).arity = 2 ∧ w₁ ≠ w₂) then
      embedOp (S ⟨k, hk.1⟩).mat
        ⟨fun x : Fin (S ⟨k, hk.1⟩).arity =>
          if x.val = 0 then (⟨w₁, hk.2.1⟩ : Fin q) else ⟨w₂, hk.2.2⟩, by
          intro x y hxy
          apply Fin.ext
          have hx := x.isLt
          have hy := y.isLt
          rcases hv with h1 | ⟨h2, hne⟩
          · omega
          · by_cases ex : x.val = 0 <;> by_cases ey : y.val = 0 <;>
              simp only [ex, ey, if_true, if_false, Fin.mk.injEq] at hxy <;> omega⟩
    else 1
  else 1

/-- The unitary of the generated circuit whose `L` slots are the consecutive blocks of `y`, the
first slot applied first. -/
def generatedUnitary {g : ℕ} (S : Fin g → Gate) (q L : ℕ) (y : Fin (L * slotBits g q) → Bool) :
    Op (Qubits q) :=
  (List.ofFn fun j : Fin L =>
    slotOp S q fun i => y (finProdFinEquiv (j, i))).reverse.prod

/-- The uniform distribution on `s` random bits. -/
def uniformBits (s : ℕ) : Measure (Qubits s) := (PMF.uniformOfFintype (Qubits s)).toMeasure

/-- Matrices carry the product σ-algebra of their entries. -/
instance matrixMeasurableSpace {m k : Type} : MeasurableSpace (Matrix m k ℂ) :=
  inferInstanceAs (MeasurableSpace (m → k → ℂ))

end MixedTomoReduction


