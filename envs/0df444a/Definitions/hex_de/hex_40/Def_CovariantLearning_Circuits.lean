-- Prove2me | Definitions.hex_de.hex_40.Def_CovariantLearning_Circuits
-- name    : CovariantLearning_Circuits
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:53:20.41396+00:00
-- url     : https://prove2.me/theorems/de40e7ec-cda3-536d-8814-ee0ed9d75531
-- title:
--   The gate model (declared encoding): gates, finite universal gate sets, circuits, register encodings, NAND post-processing, fixed-point decoding, query circuits, circuit channels
-- statement:
--   # The gate model (declared encoding)
--
--   Yoshida, Okigami, Posta, Grinko, arXiv:2609.39280v1, gate-complexity statements of Theorems 8,
--   10, 12, 18, Propositions 20, 24 and Secs. 3.5, 4.3 (pp. 19, 23, 25, 33, 37, 45, 47, 59). The paper
--   never fixes a computational model; the mission declares the standard one.
--
--   * Qubit wires form a finite type `W`; basis states are configurations `W → Fin 2`. A gate is a
--     unitary on one or two qubits; a circuit is a list of gates applied to distinct wires (first
--     element applied first). Ancilla wires start in `|0⟩`.
--   * "A fixed finite universal gate set" is any finite set `𝒢` of one- and two-qubit gates whose
--     products approximate every two-qubit unitary up to a global phase; statements hold for every such
--     `𝒢`, constants depending on `𝒢`. "One- and two-qubit gates" (Prop. 24) is the set of all of them.
--   * A `d`-dimensional register is encoded in `⌈log₂ d⌉` qubits on its first `d` basis states (binary
--     digits, least significant first); `k` qudits use `k` such registers.
--   * After the circuit, every wire is measured in the computational basis; a classical
--     post-processing step is a NAND straight-line program; its size counts as gates when the paper
--     says the classical post-processing is included. Numbers are output in fixed point: a complex
--     number uses `2(L+2)` bits (sign and `L+1` magnitude bits with `L` fractional bits, real part
--     then imaginary part).
--   * A query to an unknown map `Λ : L(ℂ^ι) → L(ℂ^κ)` acts on a register of wires `Wq` holding the
--     encodings of `ι` (input) and `κ` (output); outside the input code space it outputs `|0⟩`
--     (any fixed CPTP extension; it is irrelevant for protocols that query on code states).
-- source:
--   Yoshida, Okigami, Posta, Grinko, arXiv:2609.39280v1, gate-complexity statements of Thms. 8, 10, 12, 18, Props. 20, 24, Secs. 3.5, 4.3 (pp. 19, 23, 25, 33, 37, 45, 47, 59)

import Mathlib
import Definitions.hex_21.hex_96.Def_CovariantLearning_Basic

set_option autoImplicit false

open scoped Matrix BigOperators Kronecker ComplexOrder

noncomputable section

/-!
# The gate model (declared encoding)

Yoshida, Okigami, Posta, Grinko, arXiv:2609.39280v1, gate-complexity statements of Theorems 8,
10, 12, 18, Propositions 20, 24 and Secs. 3.5, 4.3 (pp. 19, 23, 25, 33, 37, 45, 47, 59). The paper
never fixes a computational model; the mission declares the standard one.

* Qubit wires form a finite type `W`; basis states are configurations `W → Fin 2`. A gate is a
  unitary on one or two qubits; a circuit is a list of gates applied to distinct wires (first
  element applied first). Ancilla wires start in `|0⟩`.
* "A fixed finite universal gate set" is any finite set `𝒢` of one- and two-qubit gates whose
  products approximate every two-qubit unitary up to a global phase; statements hold for every such
  `𝒢`, constants depending on `𝒢`. "One- and two-qubit gates" (Prop. 24) is the set of all of them.
* A `d`-dimensional register is encoded in `⌈log₂ d⌉` qubits on its first `d` basis states (binary
  digits, least significant first); `k` qudits use `k` such registers.
* After the circuit, every wire is measured in the computational basis; a classical
  post-processing step is a NAND straight-line program; its size counts as gates when the paper
  says the classical post-processing is included. Numbers are output in fixed point: a complex
  number uses `2(L+2)` bits (sign and `L+1` magnitude bits with `L` fractional bits, real part
  then imaginary part).
* A query to an unknown map `Λ : L(ℂ^ι) → L(ℂ^κ)` acts on a register of wires `Wq` holding the
  encodings of `ι` (input) and `κ` (output); outside the input code space it outputs `|0⟩`
  (any fixed CPTP extension; it is irrelevant for protocols that query on code states).
-/

namespace CovariantLearning

open MeasureTheory

attribute [local instance] Classical.propDecidable

/-- A one- or two-qubit gate. -/
structure Gate where
  /-- Number of qubits it acts on. -/
  k : ℕ
  hk : k = 1 ∨ k = 2
  /-- The unitary. -/
  U : Matrix (Fin k → Fin 2) (Fin k → Fin 2) ℂ
  hU : U ∈ unitary (Matrix (Fin k → Fin 2) (Fin k → Fin 2) ℂ)

/-- A gate applied to (distinct) wires of `W`. -/
structure GateApp (W : Type*) where
  g : Gate
  wires : Fin g.k ↪ W

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The unitary of a gate application on all wires. -/
def GateApp.mat (a : GateApp W) : Matrix (W → Fin 2) (W → Fin 2) ℂ :=
  Matrix.of fun y x =>
    if ∀ w, w ∉ Set.range a.wires → y w = x w then a.g.U (y ∘ a.wires) (x ∘ a.wires) else 0

/-- The unitary of a circuit (the head of the list is applied first). -/
def circU (c : List (GateApp W)) : Matrix (W → Fin 2) (W → Fin 2) ℂ :=
  c.foldl (fun acc a => a.mat * acc) 1

/-- Every gate of the circuit belongs to the gate set `gs`. -/
def OverGates (gs : Set Gate) (c : List (GateApp W)) : Prop := ∀ a ∈ c, a.g ∈ gs

/-- A finite universal gate set: finite, and circuits over it approximate every two-qubit
unitary, up to a global phase, in operator norm to any accuracy. -/
def IsFiniteUniversal (gs : Set Gate) : Prop :=
  gs.Finite ∧ ∀ V : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ,
    V ∈ unitary (Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) → ∀ ε : ℝ, 0 < ε →
      ∃ (c : List (GateApp (Fin 2))) (θ : ℝ), OverGates gs c ∧
        opNorm (Complex.exp (θ * Complex.I) • circU c - V) ≤ ε

/-- All one- and two-qubit gates (the gate set of Prop. 24 and Appendix A). -/
def allGates : Set Gate := Set.univ

/-- The all-zero configuration. -/
def zeroCfg (W : Type*) : W → Fin 2 := fun _ => 0

/-- Binary digits of `x` (least significant first) on `b` bits. -/
def binDigits (b x : ℕ) : Fin b → Fin 2 := fun p => if x.testBit p then 1 else 0

/-- Encoding of `Fin d` in `⌈log₂ d⌉` qubits. -/
def binEnc (d : ℕ) : Fin d → (Fin (Nat.clog 2 d) → Fin 2) := fun x => binDigits _ x

/-- Encoding of `k` qudits `(Fin k → Fin d)` in `k` registers of `⌈log₂ d⌉` qubits. -/
def quditsEnc (k d : ℕ) : (Fin k → Fin d) → (Fin k × Fin (Nat.clog 2 d) → Fin 2) :=
  fun x p => binDigits _ (x p.1) p.2

/-- The isometry `|x⟩ ↦ |enc x⟩` of an encoding. -/
def encMat {ι : Type*} (enc : ι → (W → Fin 2)) : Matrix (W → Fin 2) ι ℂ :=
  Matrix.of fun c x => if c = enc x then 1 else 0

/-- Extend an encoding on input wires `Wi` by `|0⟩` on ancilla wires `Wa`. -/
def withAnc {ι Wi Wa : Type*} (enc : ι → (Wi → Fin 2)) : ι → (Wi ⊕ Wa → Fin 2) :=
  fun x => Sum.elim (enc x) (zeroCfg Wa)

/-- The computational-basis outcome distribution of a state on all wires. -/
def cfgProb (ρ : Matrix (W → Fin 2) (W → Fin 2) ℂ) (c : W → Fin 2) : ℝ := (ρ c c).re

/-- The law of `F(c)` when all wires of the state `ρ` are measured and `F` is applied to the
measured configuration `c`. -/
def outLaw {Ω : Type*} [MeasurableSpace Ω] (ρ : Matrix (W → Fin 2) (W → Fin 2) ℂ)
    (F : (W → Fin 2) → Ω) : Measure Ω :=
  ∑ c, ENNReal.ofReal (cfgProb ρ c) • Measure.dirac (F c)

/-- A NAND straight-line program with inputs `In` and `m` output bits. Each step computes the
NAND of two earlier values (an input or the value of an earlier step, referenced by its index). -/
structure NandProg (In : Type*) (m : ℕ) where
  steps : List ((In ⊕ ℕ) × (In ⊕ ℕ))
  outs : Fin m → In ⊕ ℕ

/-- Evaluation of a NAND program. -/
def NandProg.eval {In : Type*} {m : ℕ} (P : NandProg In m) (x : In → Bool) : Fin m → Bool :=
  let get : List Bool → In ⊕ ℕ → Bool := fun acc r =>
    match r with
    | Sum.inl i => x i
    | Sum.inr j => acc.getD j false
  let vals := P.steps.foldl (fun acc s => acc ++ [!(get acc s.1 && get acc s.2)]) []
  fun o => get vals (P.outs o)

/-- Size (number of NAND gates) of a program. -/
def NandProg.size {In : Type*} {m : ℕ} (P : NandProg In m) : ℕ := P.steps.length

/-- A measured configuration as a bit string. -/
def cfgBits (c : W → Fin 2) : W → Bool := fun w => decide (c w = 1)

/-- Fixed-point decoding of the `e`-th complex number (`2(L+2)` bits each) of a bit string. -/
def fxEntry (L : ℕ) (bits : ℕ → Bool) (e : ℕ) : ℂ :=
  let base := e * (2 * (L + 2))
  let num : ℕ → ℝ := fun off =>
    (if bits (base + off) then -1 else 1) *
      (∑ p ∈ Finset.range (L + 1), if bits (base + off + 1 + p) then (2 : ℝ) ^ p else 0) / 2 ^ L
  (num 0 : ℂ) + (num (L + 2) : ℂ) * Complex.I

/-- Read a bit string indexed by `Fin m` as a sequence (false beyond `m`). -/
def bitSeq {m : ℕ} (b : Fin m → Bool) : ℕ → Bool := fun i => if h : i < m then b ⟨i, h⟩ else false

/-- Decoding of a `d₂ × d₁` matrix with fixed-point entries in row-major order. -/
def decodeMat (L d₂ d₁ : ℕ) {m : ℕ} (b : Fin m → Bool) : Matrix (Fin d₂) (Fin d₁) ℂ :=
  Matrix.of fun i j => fxEntry L (bitSeq b) (i * d₁ + j)

/-- Type index of a pair of words `(x, y) ∈ ([D]^k)²` given letter codes: `Σ_i (k+1)^{x_i D + y_i}`;
two pairs have the same index iff they lie in the same orbit of simultaneous permutations. -/
def typeIdx (k D : ℕ) (cx cy : Fin k → ℕ) : ℕ := ∑ i, (k + 1) ^ (cx i * D + cy i)

/-- Decoding of a permutation-invariant operator on `(ℂ^D)^{⊗k}` from its coordinates in the
orbit-sum basis `B_τ` (`τ` the type of `(x, y)`), coordinate of `τ` at position `typeIdx`. -/
def decodeTypeOp (L k D : ℕ) {m : ℕ} (b : Fin m → Bool) :
    Matrix (Fin k → Fin D) (Fin k → Fin D) ℂ :=
  Matrix.of fun x y => fxEntry L (bitSeq b) (typeIdx k D (fun i => x i) (fun i => y i))

/-- Decoding of a Choi operator on `(ℂ^d)^{⊗k} ⊗ (ℂ^d)^{⊗k}` invariant under simultaneous
permutations of the `k` input-output site pairs, from orbit-sum coordinates (sites of local
dimension `d²`, letter of site `i` coded `x_i d + a_i`). -/
def decodeChoiPerm (L k d : ℕ) {m : ℕ} (b : Fin m → Bool) :
    Matrix ((Fin k → Fin d) × (Fin k → Fin d)) ((Fin k → Fin d) × (Fin k → Fin d)) ℂ :=
  Matrix.of fun p q => fxEntry L (bitSeq b)
    (typeIdx k (d * d) (fun i => p.1 i * d + p.2 i) (fun i => q.1 i * d + q.2 i))

section Query

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {Wq : Type*} [Fintype Wq] [DecidableEq Wq]

/-- A query to `Λ` on an encoded register: `X ↦ E_κ Λ(E_ι† X E_ι) E_κ† + Tr[(1 - P_ι) X] |0⟩⟨0|`. -/
def queryEnc (Λ : Matrix ι ι ℂ → Matrix κ κ ℂ) (encI : ι → (Wq → Fin 2)) (encO : κ → (Wq → Fin 2))
    (X : Matrix (Wq → Fin 2) (Wq → Fin 2) ℂ) : Matrix (Wq → Fin 2) (Wq → Fin 2) ℂ :=
  encMat encO * Λ ((encMat encI)ᴴ * X * encMat encI) * (encMat encO)ᴴ +
    (X.trace - ((encMat encI)ᴴ * X * encMat encI).trace) •
      outer (fun c => if c = zeroCfg Wq then (1 : ℂ) else 0) (fun c => if c = zeroCfg Wq then 1 else 0)

/-- `Φ^{⊗n} ⊗ id_A` for a map `Φ` on one register (multilinear extension through matrix units),
acting on `n` registers and `a` ancilla qubits. -/
def parApply (n : ℕ) {Rst : Type*} (Φ : Matrix (Wq → Fin 2) (Wq → Fin 2) ℂ → Matrix (Wq → Fin 2) (Wq → Fin 2) ℂ)
    (X : Matrix ((Fin n → Wq → Fin 2) × Rst) ((Fin n → Wq → Fin 2) × Rst) ℂ) :
    Matrix ((Fin n → Wq → Fin 2) × Rst) ((Fin n → Wq → Fin 2) × Rst) ℂ :=
  Matrix.of fun p q => ∑ x : Fin n → Wq → Fin 2, ∑ x' : Fin n → Wq → Fin 2,
    X (x, p.2) (x', q.2) * ∏ i, Φ (Matrix.single (x i) (x' i) 1) (p.1 i) (q.1 i)

/-- Splitting of configurations of the wires `(Fin n × Wq) ⊕ Rw` into query registers and the
rest. -/
def splitCfgR (n : ℕ) (Wq Rw : Type*) :
    ((Fin n × Wq) ⊕ Rw → Fin 2) ≃ (Fin n → Wq → Fin 2) × (Rw → Fin 2) :=
  (Equiv.sumArrowEquivProdArrow _ _ _).trans (Equiv.prodCongr (Equiv.curry _ _ _) (Equiv.refl _))

/-- Splitting of configurations of the wires `(Fin n × Wq) ⊕ Fin a` into query registers and
ancillas. -/
def splitCfg (n a : ℕ) (Wq : Type*) :
    ((Fin n × Wq) ⊕ Fin a → Fin 2) ≃ (Fin n → Wq → Fin 2) × (Fin a → Fin 2) :=
  (Equiv.sumArrowEquivProdArrow _ _ _).trans (Equiv.prodCongr (Equiv.curry _ _ _) (Equiv.refl _))

/-- A parallel query circuit: `n` query registers of wires `Wq`, `a` ancilla qubits, a circuit
before and after the `n` parallel queries, and a NAND post-processing program with `m` output
bits. -/
structure ParQCircuit (n a : ℕ) (Wq : Type*) (m : ℕ) where
  pre : List (GateApp ((Fin n × Wq) ⊕ Fin a))
  post : List (GateApp ((Fin n × Wq) ⊕ Fin a))
  prog : NandProg ((Fin n × Wq) ⊕ Fin a) m

/-- Total gate count (quantum gates plus NAND gates) of a parallel query circuit. -/
def ParQCircuit.gates {n a m : ℕ} (P : ParQCircuit n a Wq m) : ℕ :=
  P.pre.length + P.post.length + P.prog.size

/-- All gates of the circuit are from `gs`. -/
def ParQCircuit.Over {n a m : ℕ} (gs : Set Gate) (P : ParQCircuit n a Wq m) : Prop :=
  OverGates gs P.pre ∧ OverGates gs P.post

/-- The final state of a parallel query circuit (before the measurement) when the queries are to
`Λ`, encoded by `encI`, `encO` on each register. -/
def ParQCircuit.finalState {n a m : ℕ} (P : ParQCircuit n a Wq m)
    (Λ : Matrix ι ι ℂ → Matrix κ κ ℂ) (encI : ι → (Wq → Fin 2)) (encO : κ → (Wq → Fin 2)) :
    Matrix ((Fin n × Wq) ⊕ Fin a → Fin 2) ((Fin n × Wq) ⊕ Fin a → Fin 2) ℂ :=
  let e := splitCfg n a Wq
  let ρ0 := outer (fun c => if c = zeroCfg _ then (1 : ℂ) else 0) (fun c => if c = zeroCfg _ then 1 else 0)
  let ρ1 := circU P.pre * ρ0 * (circU P.pre)ᴴ
  let ρ2 := Matrix.reindex e.symm e.symm (parApply n (queryEnc Λ encI encO) (Matrix.reindex e e ρ1))
  circU P.post * ρ2 * (circU P.post)ᴴ

/-- The law of the decoded output of a parallel query circuit. -/
def ParQCircuit.law {n a m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : ParQCircuit n a Wq m)
    (Λ : Matrix ι ι ℂ → Matrix κ κ ℂ) (encI : ι → (Wq → Fin 2)) (encO : κ → (Wq → Fin 2))
    (dec : (Fin m → Bool) → Ω) : Measure Ω :=
  outLaw (P.finalState Λ encI encO) fun c => dec (P.prog.eval (cfgBits c))

/-- The channel of a circuit superchannel with `n` parallel query slots (Sec. 3.5): the input
`X` on `n` encoded registers of wires `Wq` (via `encIn`; all other wires `|0⟩`), a circuit `pre`,
the `n` parallel queries to `Λ` on these registers, a circuit `post`; the output is read on the
query registers and the extra output wires `We` (the `a` ancilla wires are discarded). -/
def superChannel {n a : ℕ} {We : Type*} [Fintype We] [DecidableEq We] {ν : Type*} [Fintype ν]
    [DecidableEq ν]
    (pre post : List (GateApp ((Fin n × Wq) ⊕ (We ⊕ Fin a))))
    (Λ : Matrix ι ι ℂ → Matrix κ κ ℂ) (encI : ι → (Wq → Fin 2)) (encO : κ → (Wq → Fin 2))
    (encIn : ν → (Fin n × Wq → Fin 2)) (X : Matrix ν ν ℂ) :
    Matrix ((Fin n × Wq) ⊕ We → Fin 2) ((Fin n × Wq) ⊕ We → Fin 2) ℂ :=
  let e := splitCfgR n Wq (We ⊕ Fin a)
  let E := encMat (fun x : ν => Sum.elim (encIn x) (zeroCfg (We ⊕ Fin a)))
  let ρ1 := circU pre * (E * X * Eᴴ) * (circU pre)ᴴ
  let ρ2 := Matrix.reindex e.symm e.symm (parApply n (queryEnc Λ encI encO) (Matrix.reindex e e ρ1))
  let ρ3 := circU post * ρ2 * (circU post)ᴴ
  let f : ((Fin n × Wq) ⊕ We → Fin 2) → (Fin a → Fin 2) → ((Fin n × Wq) ⊕ (We ⊕ Fin a) → Fin 2) :=
    fun o r w => match w with
      | Sum.inl x => o (Sum.inl x)
      | Sum.inr (Sum.inl y) => o (Sum.inr y)
      | Sum.inr (Sum.inr z) => r z
  Matrix.of fun o o' => ∑ r : Fin a → Fin 2, ρ3 (f o r) (f o' r)

end Query

section StateInput

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A circuit acting on an encoded input state: input wires `Wi`, `a` ancilla qubits, a unitary
circuit and a NAND post-processing program with `m` output bits. -/
structure InQCircuit (Wi : Type*) (a m : ℕ) where
  circ : List (GateApp (Wi ⊕ Fin a))
  prog : NandProg (Wi ⊕ Fin a) m

/-- Total gate count (quantum gates plus NAND gates). -/
def InQCircuit.gates {Wi : Type*} {a m : ℕ} (P : InQCircuit Wi a m) : ℕ :=
  P.circ.length + P.prog.size

/-- The state after the circuit on the encoded input `ρ` (ancillas in `|0⟩`). -/
def InQCircuit.finalState {Wi : Type*} [Fintype Wi] [DecidableEq Wi] {a m : ℕ}
    (P : InQCircuit Wi a m) (enc : ι → (Wi → Fin 2)) (ρ : Matrix ι ι ℂ) :
    Matrix (Wi ⊕ Fin a → Fin 2) (Wi ⊕ Fin a → Fin 2) ℂ :=
  let E := encMat (withAnc (Wa := Fin a) enc)
  circU P.circ * (E * ρ * Eᴴ) * (circU P.circ)ᴴ

/-- The law of the decoded output of a circuit on an encoded input state. -/
def InQCircuit.law {Wi : Type*} [Fintype Wi] [DecidableEq Wi] {a m : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (P : InQCircuit Wi a m) (enc : ι → (Wi → Fin 2)) (ρ : Matrix ι ι ℂ)
    (dec : (Fin m → Bool) → Ω) : Measure Ω :=
  outLaw (P.finalState enc ρ) fun c => dec (P.prog.eval (cfgBits c))

end StateInput

/-- The channel of a unitary circuit on wires `Wo ⊕ Wr` with encoded input: the input is encoded
by `enc` (other wires `|0⟩`), the circuit is applied, and the wires `Wr` are discarded. -/
def circChannel {ι Wo Wr : Type*} [Fintype ι] [DecidableEq ι] [Fintype Wo] [DecidableEq Wo]
    [Fintype Wr] [DecidableEq Wr] (c : List (GateApp (Wo ⊕ Wr))) (enc : ι → (Wo ⊕ Wr → Fin 2))
    (X : Matrix ι ι ℂ) : Matrix (Wo → Fin 2) (Wo → Fin 2) ℂ :=
  let e := Equiv.sumArrowEquivProdArrow Wo Wr (Fin 2)
  let Y := circU c * (encMat enc * X * (encMat enc)ᴴ) * (circU c)ᴴ
  Matrix.of fun o o' => ∑ r : Wr → Fin 2, Y (e.symm (o, r)) (e.symm (o', r))

end CovariantLearning


