-- Prove2me | Definitions.hex_26.hex_c1.Def_RobustQAC0_BoolCircuit
-- name    : RobustQAC0_BoolCircuit
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:18:47.647437+00:00
-- url     : https://prove2.me/theorems/26c1f035-928f-5119-9329-292cf0ef3ddc
-- title:
--   Boolean circuits and the classes NC0 (and NC0 maps), AC0, AC0[$m$], ACC0, TC0
-- statement:
--   A Boolean circuit on $N$ inputs is a list of gates in topological order; wire $N+i$ is the output of gate $i$, and every gate reads earlier wires only (unrestricted fanout). Gate kinds: $\neg$ (fan-in 1), AND, OR (any fan-in; the empty AND is $1$, the empty OR is $0$), $\mathrm{MOD}_m$ with $\mathrm{MOD}_m(y)=1$ iff $\sum_iy_i\not\equiv0\pmod m$, and $\mathrm{THR}_{\ge k}$. The depth is the maximal number of gates on a path from an input to an output; the size is the number of gates.
--
--   A **language** is a family $L=(L_N:\{0,1\}^N\to\{0,1\})_N$. A language is in a class if it is exactly decided by circuits over the class's basis, with one depth bound $D$ and one size bound $c(N+1)^c$ for every $N$ (non-uniform):
--   - **AC0**: $\{\neg,\mathrm{AND},\mathrm{OR}\}$;
--   - **AC0[$m$]**: $\{\neg,\mathrm{AND},\mathrm{OR},\mathrm{MOD}_m\}$;
--   - **ACC0** $=\bigcup_{m\ge2}\mathrm{AC0}[m]$;
--   - **TC0**: $\{\neg\}\cup\{\mathrm{THR}_{\ge k}:k\ge0\}$.
--
--   An **NC0 map** $h=(h_N:\{0,1\}^N\to\{0,1\}^{q(N)})$ has polynomial output length $q(N)\le c(N+1)^c$ and is computed by circuits over $\{\neg,\mathrm{AND},\mathrm{OR}\}$ of fan-in at most $2$, depth at most $D$ and size at most $c(N+1)^c$.
--
--   **Formalization Note** The paper describes these classes informally and refers to [AB09, J+12]; these are the standard definitions. The fan-in bound $2$ for NC0 is one choice of "bounded fan-in"; any constant bound gives the same class.
-- source:
--   Grier, Morris, Wu, The Robustness of QAC0, arXiv:2610.02154v1, Section 2, p. 6

import Mathlib
import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit

/-!
# Boolean circuits and the classes NC0, AC0, AC0[m], ACC0, TC0

Grier, Morris, Wu, *The Robustness of QAC⁰*, arXiv:2610.02154v1, Section 2, p. 6. The paper gives
informal descriptions and refers to [AB09, J+12]; this module states the standard
(non-uniform) definitions.

* A Boolean circuit on `N` inputs with `out` outputs is a list of gates in topological order.
  Wires `0, …, N − 1` are the inputs, wire `N + i` is the output of gate `i`; every gate reads
  earlier wires only. Fan-in is the number of wires a gate reads (unbounded unless the basis
  bounds it); fanout is unrestricted (a wire may be read any number of times).
* Gate kinds: `¬` (fan-in 1), `AND`, `OR` (the empty AND is `1`, the empty OR is `0`),
  `MOD_m` with the usual convention `MOD_m(y) = 1` iff `Σ y_i ≢ 0 (mod m)`, and `THR_{≥k}`.
* depth = the maximal number of gates on a path from an input to an output (inputs have depth
  `0`); size = the number of gates (p. 6).
* A language is a family of Boolean functions `L_N : {0,1}^N → {0,1}`, one per input length.
  A class of languages is "exactly decided by constant-depth polynomial-size circuits over a
  basis": one depth bound `D` and one polynomial `c (N + 1)^c` for all `N`.
* NC0: bounded fan-in (here `≤ 2`) over `{¬, AND, OR}`; also NC0 *maps* with polynomially many
  output bits (p. 6). AC0: `{¬, AND, OR}`. AC0[m]: `{¬, AND, OR, MOD_m}`.
  ACC0 = `⋃_{m ≥ 2} AC0[m]`. TC0: `{¬} ∪ {THR_{≥k} : k ≥ 0}`.
-/

namespace RobustQAC0

open QAlgorithms

/-- A language: one Boolean function `L_N : {0,1}^N → {0,1}` per input length `N`. -/
abbrev Language := (N : ℕ) → Qubits N → Bool

/-- The kinds of Boolean gates used by the classes of p. 6. -/
inductive BGateKind
  /-- Negation `¬` (fan-in 1). -/
  | neg
  /-- `AND` of any fan-in. -/
  | and
  /-- `OR` of any fan-in. -/
  | or
  /-- `MOD_m`: `1` iff the number of ones among the inputs is not divisible by `m`. -/
  | modm (m : ℕ)
  /-- `THR_{≥k}`: `1` iff at least `k` inputs are `1`. -/
  | thr (k : ℕ)
  deriving DecidableEq

/-- A Boolean gate: its kind and the (indices of the) wires it reads. -/
structure BGate where
  /-- The kind of the gate. -/
  kind : BGateKind
  /-- The wires read by the gate. -/
  inputs : List ℕ

/-- The value of a gate given the values of the wires computed so far. -/
def BGate.eval (vals : List Bool) (g : BGate) : Bool :=
  let ins := g.inputs.map fun j => vals.getD j false
  match g.kind with
  | .neg => !(ins.headD false)
  | .and => ins.all id
  | .or => ins.any id
  | .modm m => decide (ins.count true % m ≠ 0)
  | .thr k => decide (k ≤ ins.count true)

/-- A Boolean circuit with `N` inputs and `out` outputs, gates in topological order. -/
structure BCircuit (N out : ℕ) where
  /-- The gates; gate `i` computes wire `N + i`. -/
  gates : List BGate
  /-- The wire carrying each output bit. -/
  outputs : Fin out → ℕ
  /-- Gate `i` reads only inputs and earlier gates. -/
  wf_gates : ∀ i : Fin gates.length, ∀ j ∈ (gates.get i).inputs, j < N + i.val
  /-- Negation gates have fan-in `1`. -/
  wf_neg : ∀ g ∈ gates, g.kind = .neg → g.inputs.length = 1
  /-- Outputs are existing wires. -/
  wf_out : ∀ o, outputs o < N + gates.length

/-- The values of all wires on input `x` (inputs first, then the gates in order). -/
def BCircuit.wireValues {N out : ℕ} (C : BCircuit N out) (x : Qubits N) : List Bool :=
  C.gates.foldl (fun vs g => vs ++ [g.eval vs]) (List.ofFn x)

/-- The output of the circuit on input `x`. -/
def BCircuit.eval {N out : ℕ} (C : BCircuit N out) (x : Qubits N) : Qubits out :=
  fun o => (C.wireValues x).getD (C.outputs o) false

/-- The depths of all wires: inputs have depth `0`, a gate has depth `1 +` the maximal depth of
the wires it reads. -/
def BCircuit.wireDepths {N out : ℕ} (C : BCircuit N out) : List ℕ :=
  C.gates.foldl (fun ds g => ds ++ [1 + (g.inputs.map fun j => ds.getD j 0).foldl max 0])
    (List.replicate N 0)

/-- The depth of the circuit: the maximal depth of an output wire (p. 6). -/
def BCircuit.depth {N out : ℕ} (C : BCircuit N out) : ℕ :=
  (List.ofFn fun o => C.wireDepths.getD (C.outputs o) 0).foldl max 0

/-- The size of the circuit: its number of gates (p. 6). -/
def BCircuit.size {N out : ℕ} (C : BCircuit N out) : ℕ :=
  C.gates.length

/-- The basis `{¬, AND, OR}` of AC0 (unbounded fan-in). -/
def ac0Basis (g : BGate) : Prop :=
  g.kind = .neg ∨ g.kind = .and ∨ g.kind = .or

/-- The basis `{¬, AND, OR, MOD_m}` of AC0[m]. -/
def ac0ModBasis (m : ℕ) (g : BGate) : Prop :=
  ac0Basis g ∨ g.kind = .modm m

/-- The basis `{¬} ∪ {THR_{≥k} : k ≥ 0}` of TC0 (unbounded fan-in). -/
def tc0Basis (g : BGate) : Prop :=
  g.kind = .neg ∨ ∃ k : ℕ, g.kind = .thr k

/-- The bounded fan-in basis of NC0: `¬`, `AND`, `OR` with fan-in at most `2`. -/
def nc0Basis (g : BGate) : Prop :=
  ac0Basis g ∧ g.inputs.length ≤ 2

/-- `L` is exactly decided by constant-depth polynomial-size Boolean circuits over the basis
`B`: one depth bound `D` and one polynomial bound `c (N + 1)^c` work for every input length
`N` (non-uniform). -/
def InBoolClass (B : BGate → Prop) (L : Language) : Prop :=
  ∃ D c : ℕ, ∀ N : ℕ, ∃ C : BCircuit N 1, (∀ g ∈ C.gates, B g) ∧ C.depth ≤ D ∧
    C.size ≤ c * (N + 1) ^ c ∧ ∀ x : Qubits N, C.eval x 0 = L N x

/-- **AC0** (p. 6). -/
def InAC0 (L : Language) : Prop :=
  InBoolClass ac0Basis L

/-- **AC0[m]** (p. 6). -/
def InAC0Mod (m : ℕ) (L : Language) : Prop :=
  InBoolClass (ac0ModBasis m) L

/-- **ACC0** `= ⋃_{m ≥ 2} AC0[m]` (p. 6). -/
def InACC0 (L : Language) : Prop :=
  ∃ m : ℕ, 2 ≤ m ∧ InAC0Mod m L

/-- **TC0** (p. 6). -/
def InTC0 (L : Language) : Prop :=
  InBoolClass tc0Basis L

/-- **NC0 maps** with polynomially many output bits (p. 6): `h_N : {0,1}^N → {0,1}^{q(N)}`
with `q(N) ≤ c (N + 1)^c`, computed by bounded fan-in circuits of depth `≤ D` and size
`≤ c (N + 1)^c`, for every `N`. -/
def IsNC0Map (q : ℕ → ℕ) (h : (N : ℕ) → Qubits N → Qubits (q N)) : Prop :=
  ∃ D c : ℕ, ∀ N : ℕ, q N ≤ c * (N + 1) ^ c ∧ ∃ C : BCircuit N (q N), (∀ g ∈ C.gates, nc0Basis g) ∧
    C.depth ≤ D ∧ C.size ≤ c * (N + 1) ^ c ∧ ∀ x : Qubits N, C.eval x = h N x

/-! ### Sanity checks -/

example : BGate.eval [true, false, true] ⟨.thr 2, [0, 1, 2]⟩ = true := by decide

example : BGate.eval [true, false, true] ⟨.modm 2, [0, 1, 2]⟩ = false := by decide

example : BGate.eval [true, false, true] ⟨.modm 3, [0, 1, 2]⟩ = true := by decide

/-- The one-gate circuit `AND(x₀, x₁)` (a test object). -/
private def andCircuit : BCircuit 2 1 where
  gates := [⟨.and, [0, 1]⟩]
  outputs := fun _ => 2
  wf_gates := by decide
  wf_neg := by decide
  wf_out := by decide

example : andCircuit.eval ![true, true] 0 = true ∧ andCircuit.eval ![true, false] 0 = false := by
  decide

example : andCircuit.depth = 1 ∧ andCircuit.size = 1 := by decide

end RobustQAC0


