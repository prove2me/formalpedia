-- Prove2me | Definitions.hex_2e.hex_43.Def_MatDiffQ_Circuit
-- name    : MatDiffQ_Circuit
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:51:30.257537+00:00
-- url     : https://prove2.me/theorems/2e43ee8e-ea0a-56b4-a5c9-53eebc592877
-- title:
--   Oracle circuits, query and gate counts, block-encodings and Problem 1 access
-- statement:
--   The quantum query model of arXiv:2605.16195v1 (the paper uses it without defining it).
--
--   * Registers are qubit wires; a basis label of $w$ wires is a bit string. Matrices act on $n$ system qubits ($N=2^n$).
--   * A **gate** is an arbitrary one- or two-qubit unitary on chosen wires (an additional/primitive gate), or a **query**: an oracle unitary or its inverse on chosen wires, optionally controlled by one further wire. Every query (forward, inverse, controlled) counts as one query to its oracle; queries are not gates.
--   * An **oracle circuit** starts all wires in $|0\dots0\rangle$, applies its gates, measures every wire in the computational basis and outputs a classical function of the outcome; `prob` is the Born-rule probability of an output event.
--   * $U$ on $k+a$ wires is a $(\lambda,a,\epsilon)$-**block-encoding** of $A$ on the first $k$ wires if $U$ is unitary and $\|A-\lambda(\langle0|_a\otimes1)U(|0\rangle_a\otimes1)\|\le\epsilon$ (pp. 16, 20; ancillas = the last $a$ wires). Problem 1's encodings are exact ($\epsilon=0$). A state preparation is a unitary with $U|0\rangle=v$.
--   * The clock register holds $m$ in binary on $c$ qubits. `PrepWithin U ψ ε`: the component of $U|0\rangle$ on which all flag/work wires are $0$ is within $\epsilon$ of the target $\psi$ (which vanishes on clock values $\ge L$), i.e. $U|0\rangle$ is within $\epsilon$ of $|0\rangle_f\psi+|0^\perp\rangle$ for some $|0^\perp\rangle$ with flag $\ne0$. `IsClockBlockEncoding`: a block-encoding of an operator on (clock values $<L$)$\otimes$system, compared on those clock values.
--   * Time-dependent oracles carry an $r$-qubit time register: $\sum_{j<J}|j\rangle\langle j|\otimes A(\tau_j)$, $J=2^r$, $\tau_j=jt/J$ ((B2)-(B4)), and $1\otimes D$ (B5).
--   * **Problem 1 access** (p. 2): $U_A,U_B,U_C,U_D$ exact block-encodings of $A/a,B/b,C/c,D/d$ with `nanc` ancillas, $U_\phi|0\rangle=\phi$, $U_\psi|0\rangle=\psi$; `AccessT` is the time-dependent version (B2)-(B5).
--   * $\Lambda=\sum_x(\ell(x)+\ell(1/x))$ over a list of parameters, the argument of the polylogarithmic factors.
--
--   **Formalization Note** Problem 1's "$a\ge\|A\|$" and $\|\phi\|=1$ are consequences of the access predicate. The model allows controlled queries throughout, as Theorems 13 and 22 use.
-- source:
--   Simon, Berry, Somma, Efficient quantum algorithm for linear matrix differential equations and applications to open quantum systems, arXiv:2605.16195v1, Problem 1, p. 2; block-encodings, pp. 2, 16, 20; (A3), p. 9; (B2)-(B5), p. 29

import Mathlib
import Definitions.hex_68.hex_da.Def_MatDiffQ_Basic

/-!
Simon, Berry, Somma, arXiv:2605.16195v1 — the quantum query model (Problem 1, p. 2; the
block-encoding conventions of pp. 2, 16, 20; Appendix B's time register, p. 29).

The paper does not define its circuit model; this file fixes the standard one.

* Registers are qubit wires: a basis state of `w` wires is `Bits w = Fin w → Bool`; the system of
  the matrices is `n` qubits (`N = 2ⁿ`, p. 16).
* A circuit is a list of gates. A gate is either an **arbitrary one- or two-qubit unitary** on
  chosen wires (an "additional / primitive / arbitrary gate"), or a **query**: an oracle unitary,
  or its inverse, on chosen wires, optionally controlled by one further wire. Every query, forward,
  inverse or controlled, counts as one query to its oracle; queries are not gates.
* An **oracle circuit** starts in `|0…0⟩`, runs its gates, measures every wire in the
  computational basis and outputs a classical function of the outcome (intermediate measurements
  are deferred; classical post-processing is free).
* A unitary `U` on `k + a` wires is a `(λ, a, ε)`-**block-encoding** of an operator `A` on the
  first `k` wires if `‖A − λ (⟨0|_a ⊗ 1) U (|0⟩_a ⊗ 1)‖ ≤ ε` (pp. 16, 20); the ancillas are the
  last `a` wires. Problem 1's encodings are exact (`ε = 0`, `λ` = the given norm bound).
* The clock register `|m⟩` of `c` qubits holds `m` in binary. A prepared state must have
  (approximately) zero amplitude on clock values `≥ L` (the paper's states have none); a
  block-encoded clock operator (`V_A`, `I_{C,D}`) is compared on the clock values `< L`, where
  the paper's `L × L`-block operator is defined.
* Time-dependent oracles (Appendix B, (B2)-(B5)) carry an `r`-qubit time register holding
  `j ∈ {0, …, J−1}`, `J = 2^r`, `τ_j = j t / J`.
-/

namespace MatDiffQ

open scoped Matrix

/-- Computational-basis labels of `w` qubits. -/
abbrev Bits (w : ℕ) := Fin w → Bool

/-- Operators on `w` qubits. -/
abbrev Op (w : ℕ) := Matrix (Bits w) (Bits w) ℂ

/-- The all-zero basis label `0…0`. -/
def zeroBits (w : ℕ) : Bits w := fun _ => false

/-- The state `|0…0⟩`. -/
def ket0 (w : ℕ) : Bits w → ℂ := fun x => if x = zeroBits w then 1 else 0

/-- The integer held in binary by a register (`x i` is the bit of weight `2^i`). -/
def bval {c : ℕ} (x : Bits c) : ℕ := ∑ i : Fin c, if x i then 2 ^ (i : ℕ) else 0

/-- `U` is unitary. -/
def IsUnitary {w : ℕ} (U : Op w) : Prop := U ∈ Matrix.unitaryGroup (Bits w) ℂ

/-- The top-left block `(⟨0|_a ⊗ 1) U (|0⟩_a ⊗ 1)` of an operator on `k + a` wires
(system = the first `k` wires, ancillas = the last `a` wires). -/
def topBlock {k a : ℕ} (U : Op (k + a)) : Op k :=
  fun x y => U (Fin.append x (zeroBits a)) (Fin.append y (zeroBits a))

/-- `U` is a `(λ, a, ε)`-**block-encoding** of `A` (pp. 16, 20): `U` is unitary and
`‖A − λ (⟨0|_a ⊗ 1) U (|0⟩_a ⊗ 1)‖ ≤ ε`. With `ε = 0` this is Problem 1's exact
"`(⟨0| ⊗ 1) U (|0⟩ ⊗ 1) = A/λ`" (p. 2). -/
def IsBlockEncoding {k a : ℕ} (lam eps : ℝ) (U : Op (k + a)) (A : Op k) : Prop :=
  IsUnitary U ∧ specNorm (A - (lam : ℂ) • topBlock U) ≤ eps

/-- `U` is a state-preparation unitary for `v`: unitary with `U|0⟩ = v` (p. 2). -/
def IsStatePrep {w : ℕ} (U : Op w) (v : Bits w → ℂ) : Prop :=
  IsUnitary U ∧ U *ᵥ ket0 w = v

/-- `U` (on `k` wires) acting on the wires `p` of a `w`-wire register, identity elsewhere. -/
def onWires {w k : ℕ} (p : Fin k ↪ Fin w) (U : Op k) : Op w :=
  fun x y => if ∀ i, (∀ j, p j ≠ i) → x i = y i then U (x ∘ p) (y ∘ p) else 0

/-- `V` controlled by the wire `c` (applied when `c` is `1`). -/
def ctrlOn {w : ℕ} (c : Fin w) (V : Op w) : Op w :=
  fun x y => if x c = true then V x y else if x = y then 1 else 0

/-- A gate on `w` wires: an arbitrary one- or two-qubit unitary on chosen wires, or a query to
the oracle `j` (acting on `width j` wires), possibly its inverse, possibly controlled by one
wire outside the ones it acts on. -/
inductive Gate (ι : Type) (width : ι → ℕ) (w : ℕ) : Type where
  | elem (k : ℕ) (hk : k = 1 ∨ k = 2) (p : Fin k ↪ Fin w) (G : Op k) (hG : IsUnitary G)
  | query (j : ι) (inv : Bool) (ctrl : Option (Fin w)) (p : Fin (width j) ↪ Fin w)
      (hc : ∀ c, ctrl = some c → ∀ i, p i ≠ c)

namespace Gate

variable {ι : Type} {width : ι → ℕ} {w : ℕ}

/-- The matrix of a gate, given the oracle unitaries `O j`. -/
def mat (O : ∀ j, Op (width j)) : Gate ι width w → Op w
  | elem _ _ p G _ => onWires p G
  | query j inv ctrl p _ =>
    match ctrl with
    | none => onWires p (if inv then (O j)ᴴ else O j)
    | some c => ctrlOn c (onWires p (if inv then (O j)ᴴ else O j))

/-- Is this an (additional, non-query) one- or two-qubit gate? -/
def isElem : Gate ι width w → Bool
  | elem .. => true
  | query .. => false

/-- Is this a query (forward, inverse or controlled) to the oracle `j`? -/
def isQueryTo [DecidableEq ι] (j : ι) : Gate ι width w → Bool
  | elem .. => false
  | query j' .. => decide (j' = j)

end Gate

section Circuits

variable {ι : Type} {width : ι → ℕ} {w : ℕ}

/-- The unitary implemented by a gate list (the first gate acts first). -/
def runMat (O : ∀ j, Op (width j)) (gs : List (Gate ι width w)) : Op w :=
  gs.foldl (fun M g => g.mat O * M) 1

/-- Number of queries (forward, inverse or controlled) to the oracle `j`. -/
def queries [DecidableEq ι] (gs : List (Gate ι width w)) (j : ι) : ℕ :=
  gs.countP (Gate.isQueryTo j)

/-- Total number of queries to all oracles. -/
def totalQueries [Fintype ι] [DecidableEq ι] (gs : List (Gate ι width w)) : ℕ :=
  ∑ j, queries gs j

/-- Number of additional (one- and two-qubit) gates. -/
def gateCount (gs : List (Gate ι width w)) : ℕ := gs.countP Gate.isElem

end Circuits

/-- An **oracle circuit** with classical output in `Out`: `w` wires started in `|0…0⟩`, a gate
list, and a classical post-processing `out` of the final computational-basis measurement. -/
structure OracleCircuit (ι : Type) (width : ι → ℕ) (Out : Type) where
  w : ℕ
  gates : List (Gate ι width w)
  out : Bits w → Out

namespace OracleCircuit

variable {ι : Type} {width : ι → ℕ} {Out : Type}

/-- The final state `U|0…0⟩` with the oracles `O`. -/
def finalState (C : OracleCircuit ι width Out) (O : ∀ j, Op (width j)) : Bits C.w → ℂ :=
  runMat O C.gates *ᵥ ket0 C.w

open Classical in
/-- The probability that the output satisfies `P` (Born rule on the final measurement). -/
noncomputable def prob (C : OracleCircuit ι width Out) (O : ∀ j, Op (width j))
    (P : Out → Prop) : ℝ :=
  ∑ x, if P (C.out x) then Complex.normSq (C.finalState O x) else 0

end OracleCircuit

section Registers

/-- The system part (first `n` wires) of a label of `n + c` wires. -/
def sysPart {n c : ℕ} (x : Bits (n + c)) : Bits n := x ∘ Fin.castAdd c

/-- The second part (last `c` wires: clock or time register) of a label of `n + c` wires. -/
def regPart {n c : ℕ} (x : Bits (n + c)) : Bits c := x ∘ Fin.natAdd n

/-- The basis label of the clock value `m` on `c` qubits (binary, bit `i` of weight `2^i`). -/
def toBits (c m : ℕ) : Bits c := fun i => Nat.testBit m i

/-- The block of an operator on `n + c` wires (system first, then a `c`-qubit clock) on the clock
values `0, …, L−1`: the matrix `⟨m, s| T |m′, s′⟩`, `m, m′ < L`. -/
def clockBlock {n c : ℕ} (L : ℕ) (T : Op (n + c)) : Matrix (Fin L × Bits n) (Fin L × Bits n) ℂ :=
  fun p q => T (Fin.append p.2 (toBits c p.1)) (Fin.append q.2 (toBits c q.1))

/-- `U` (on `(n + c) + a` wires) is a `(λ, a, ε)`-block-encoding of the operator `T` on
`clock ⊗ system` with clock values `0, …, L−1` (`L ≤ 2^c`): `U` is unitary and
`‖T − λ · (⟨0|_a ⊗ 1) U (|0⟩_a ⊗ 1)‖ ≤ ε` on the span of the clock values `< L`. -/
def IsClockBlockEncoding {n c a L : ℕ} (lam eps : ℝ) (U : Op ((n + c) + a))
    (T : Matrix (Fin L × Bits n) (Fin L × Bits n) ℂ) : Prop :=
  L ≤ 2 ^ c ∧ IsUnitary U ∧ specNorm (T - (lam : ℂ) • clockBlock L (topBlock U)) ≤ eps

/-- The amplitudes `⟨s, m, 0_f| U |0⟩` of `U|0⟩` on the branch where the `f` flag/work wires
are `0`, as a function of the clock label `m` and the system label `s`
(wires: system `n`, then clock `c`, then flag/work `f`). -/
def goodBranch {n c f : ℕ} (U : Op ((n + c) + f)) (m : Bits c) (s : Bits n) : ℂ :=
  (U *ᵥ ket0 ((n + c) + f)) (Fin.append (Fin.append s m) (zeroBits f))

/-- **History-state preparation within `ε`**: `U|0⟩_f|0⟩_clock|0⟩_sys` is within `ε` (Euclidean
distance) of `|0⟩_f ⊗ ψ + |0⊥⟩` for some `|0⊥⟩` supported on flag/work labels `≠ 0`, where the
target `ψ` lives on clock values `< L` (and is `0` on the other clock values). The optimal `|0⊥⟩`
is the flag-`≠0` part of `U|0⟩`, so this is the displayed inequality. -/
def PrepWithin {n c f : ℕ} (U : Op ((n + c) + f)) {L : ℕ} (ψ : Fin L × Bits n → ℂ) (ε : ℝ) :
    Prop :=
  ∑ m : Bits c, ∑ s : Bits n,
    ‖goodBranch U m s - (if h : bval m < L then ψ (⟨bval m, h⟩, s) else 0)‖ ^ 2 ≤ ε ^ 2

/-- The time-register block `∑_{j<J} |j⟩⟨j| ⊗ A(τ_j)` with `J = 2^r`, `τ_j = j t / J`
((B2)-(B4), p. 29; (B61), p. 36), on `n + r` wires (system first, then the time register). -/
noncomputable def timeDiag {n r : ℕ} (A : ℝ → Op n) (t : ℝ) : Op (n + r) :=
  fun x y => if regPart x = regPart y then
    A (t * bval (regPart x) / 2 ^ r) (sysPart x) (sysPart y) else 0

/-- `1 ⊗ D` on `n + r` wires ((B5), p. 29). -/
def idTensor {n r : ℕ} (D : Op n) : Op (n + r) :=
  fun x y => if regPart x = regPart y then D (sysPart x) (sysPart y) else 0

end Registers

/-- The oracles of Problem 1 (p. 2): the block-encodings `U_A, U_B, U_C, U_D` and the state
preparations `U_ϕ, U_ψ`. -/
inductive Orc
  | A | B | C | D | phi | psi
  deriving DecidableEq

instance : Fintype Orc :=
  ⟨{.A, .B, .C, .D, .phi, .psi}, fun x => by cases x <;> simp⟩

/-- Wires of each oracle of Problem 1 (time-independent): `n` system qubits plus `nanc` ancillas
for a block-encoding, `n` for a state preparation. -/
def width (n nanc : ℕ) : Orc → ℕ
  | .A => n + nanc
  | .B => n + nanc
  | .C => n + nanc
  | .D => n + nanc
  | .phi => n
  | .psi => n

/-- Wires of each oracle in the time-dependent setting (B2)-(B5): system `n`, time register `r`,
ancillas `nanc` for a block-encoding; `n` for a state preparation. -/
def widthT (n r nanc : ℕ) : Orc → ℕ
  | .A => (n + r) + nanc
  | .B => (n + r) + nanc
  | .C => (n + r) + nanc
  | .D => (n + r) + nanc
  | .phi => n
  | .psi => n

/-- **Problem 1 access** (p. 2): `O A, O B, O C, O D` are exact block-encodings of
`A/a, B/b, C/c, D/d` with `nanc` ancilla qubits, and `O phi`, `O psi` prepare `ϕ`, `ψ`.
(A block-encoding forces `‖A‖ ≤ a` etc., and a state preparation forces `‖ϕ‖ = 1`.) -/
def Access (n nanc : ℕ) (a b c d : ℝ) (A B C D : Op n) (ϕ ψ : Bits n → ℂ)
    (O : ∀ j : Orc, Op (width n nanc j)) : Prop :=
  IsBlockEncoding (k := n) (a := nanc) a 0 (O .A) A ∧
  IsBlockEncoding (k := n) (a := nanc) b 0 (O .B) B ∧
  IsBlockEncoding (k := n) (a := nanc) c 0 (O .C) C ∧
  IsBlockEncoding (k := n) (a := nanc) d 0 (O .D) D ∧
  IsStatePrep (w := n) (O .phi) ϕ ∧ IsStatePrep (w := n) (O .psi) ψ

/-- **Time-dependent access** (B2)-(B5), p. 29, at the grid `τ_j = j t / 2^r`:
`O A, O B, O C` are exact block-encodings of `∑_j |j⟩⟨j| ⊗ A(τ_j)/a` (etc.), `O D` of
`1 ⊗ D/d`, and `O phi`, `O psi` prepare `ϕ`, `ψ`. -/
def AccessT (n r nanc : ℕ) (t a b c d : ℝ) (A B C : ℝ → Op n) (D : Op n) (ϕ ψ : Bits n → ℂ)
    (O : ∀ j : Orc, Op (widthT n r nanc j)) : Prop :=
  IsBlockEncoding (k := n + r) (a := nanc) a 0 (O .A) (timeDiag A t) ∧
  IsBlockEncoding (k := n + r) (a := nanc) b 0 (O .B) (timeDiag B t) ∧
  IsBlockEncoding (k := n + r) (a := nanc) c 0 (O .C) (timeDiag C t) ∧
  IsBlockEncoding (k := n + r) (a := nanc) d 0 (O .D) (idTensor D) ∧
  IsStatePrep (w := n) (O .phi) ϕ ∧ IsStatePrep (w := n) (O .psi) ψ

/-- The polylogarithmic argument `Λ = ∑_x (ℓ(x) + ℓ(1/x))` over a list of parameters: `Õ(g)`
and "larger by polylogarithmic factors" are read as `≤ C · g · Λ^κ` with universal `C, κ`. -/
noncomputable def polyLogArg (xs : List ℝ) : ℝ := (xs.map fun x => ell x + ell x⁻¹).sum

end MatDiffQ


