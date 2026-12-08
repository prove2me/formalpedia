-- Prove2me | Definitions.hex_48.hex_f5.Def_QACTC0_BoolCircuit
-- name    : QACTC0_BoolCircuit
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:17:54.043343+00:00
-- url     : https://prove2.me/theorems/48f50d81-a563-5fe7-98d8-09a5ac1c6d49
-- title:
--   Classical circuits over a gate set; depth, size, fanout; $\mathsf{AC}^0$, $\mathsf{AC}^0[m]$, $\mathsf{ACC}^0$, $\mathsf{TC}^0$
-- statement:
--   Boolean circuits and the classical classes of §2 (pp. 8–9). A circuit on $n$ inputs has gates in topological order; each gate reads any number of wires (input variables or earlier gates) and applies a Boolean function of them. **Depth** is the maximal number of gates on a path from an input; **size** is the number of gates; **fanout** is the maximal number of output wires of an input variable or gate. A circuit has **gate set** $G$ if every gate computes a function in $G$.
--
--   * $\mathsf{AC}^0$: constant-depth polynomial-size circuits over $\{\neg,\mathrm{AND},\mathrm{OR}\}$ (unbounded fanin and fanout) deciding the language exactly;
--   * $\mathsf{AC}^0[m]$: the same over $\{\neg,\mathrm{AND},\mathrm{OR},\mathrm{MOD}_m\}$; $\mathsf{ACC}^0=\bigcup_{m\ge2}\mathsf{AC}^0[m]$;
--   * $\mathsf{TC}^0$: the same over $\{\neg,(\mathrm{Th}_{\ge k})_{k\ge0}\}$;
--   * circuits of **symmetric gates** (Theorem 21): every gate computes a symmetric function of its inputs.
--
--   A language is a family $L=(L_n)_n$, $L_n:\{0,1\}^n\to\{0,1\}$; "constant-depth polynomial-size" means one depth $d$ and one $K$ with size $\le K(n+1)^K$ for every $n$ (non-uniform).
--
--   **Formalization Note** Gate $j$ reads the list `srcs j` (input variables `inl i`, earlier gates `inr j'`), so circuits are acyclic by construction and each input has exactly one evaluation; `Computes` asks that the output wire carry $f(x)$ in it. `DepthLE d` gives every gate a level in $[1,d]$ above the levels of the gates it reads. Fanout counts input variables' wires (otherwise $\neg\neg$ would copy inputs for free) and repeated wires with multiplicity. Arity-zero gates are constants.
-- source:
--   Grier, Morris, Wu, QAC⁰ Contains TC⁰ (with Many Copies of the Input), arXiv:2601.03243v1, §2, pp. 8–9; Theorem 21, p. 16

import Mathlib
import Definitions.hex_97.hex_91.Def_QACTC0_BoolFns

/-!
# Classical Boolean circuits over a gate set, and the classes `AC⁰`, `AC⁰[m]`, `ACC⁰`, `TC⁰`

Grier, Morris, Wu, arXiv:2601.03243v1, §2, pp. 8–9: "In a Boolean circuit, every gate evaluates
some Boolean function on the input wires and forwards the outcome through its output wires. For a
Boolean circuit, depth is the maximal length from an input bit to output and size is the total
number of gates; fanin is the maximal number of input wires of each gate, fanout is the maximal
number of output wires of each gate, and gate set is the set of different gates." p. 9: "AC⁰ is the
set of languages that can be exactly decided by constant-depth polynomial-size Boolean circuits of
gate set `{¬, AND, OR}`. AC⁰[m] … of gate set `{¬, AND, OR, MOD_m}`. ACC⁰ is the union of AC⁰[m] for
all `m ≥ 2`. TC⁰ … of gate set `{¬, (Th_{≥k})_{k≥0}}`." Theorem 21 (p. 16): "a constant-depth
polynomial-size classical circuit of symmetric gates".

**Formalization Note.**
* A circuit on `n` inputs has `size` gates `0, …, size − 1` in topological order. Gate `j` reads the
  list `srcs j` of wires, each an input variable `inl i` or an earlier gate `inr j'` with `j' < j`
  (`acyclic`); a wire may be read several times. Fanin is unbounded. Gate `j` computes the Boolean
  function `fn j` of the values on its wires, in the order of `srcs j`. The output is a wire `out`
  (an input variable or a gate).
* Evaluation: a valuation `val` of the gates is consistent with the input `x` if every gate's value
  is its function of its wires. By acyclicity there is exactly one consistent valuation for each
  `x`, so `Computes` (some consistent valuation has the right output) says that the circuit's value
  is `f x`.
* `DepthLE d`: a level `lev j ∈ [1, d]` for every gate, strictly above the levels of the gates it
  reads; this bounds every input-to-gate path by `d` gates. (A gate on no path to the output can be
  deleted without changing the function, the size bound or increasing the fanout.)
* `fanout`: the maximum, over input variables and gates, of the number of output wires, counted
  with multiplicity. Input variables count (the paper's lower bounds in Appendix B would otherwise
  be void, since a variable could be copied by `¬¬`).
* A gate set is a predicate on Boolean functions of every arity, closed under nothing: `¬` is the
  arity-one negation, `AND_k`, `OR_k`, `Th_{≥t}`, `MOD_m`, symmetric gates are of any arity `k ≥ 0`
  (arity-zero gates are constants). Gates are compared as functions.
* A language is a family `L : (n : ℕ) → (Fin n → Bool) → Bool`. "Constant-depth polynomial-size"
  is one depth `d` and one `K` with size `≤ K(n+1)^K` for every `n`; circuits are non-uniform
  (p. 11). Exact decision: the circuit computes `L n`.
-/

namespace QACTC0

/-- A Boolean circuit on `n` input variables (pp. 8–9). -/
structure BoolCircuit (n : ℕ) where
  /-- The number of gates. -/
  size : ℕ
  /-- The wires read by gate `j`: input variables `inl i` or gates `inr j'`. -/
  srcs : Fin size → List (Fin n ⊕ Fin size)
  /-- Gate `j` reads only input variables and earlier gates. -/
  acyclic : ∀ j : Fin size, ∀ j' : Fin size, Sum.inr j' ∈ srcs j → j' < j
  /-- The Boolean function computed by gate `j`, of the values on its wires in order. -/
  fn : (j : Fin size) → (Fin (srcs j).length → Bool) → Bool
  /-- The output wire. -/
  out : Fin n ⊕ Fin size

namespace BoolCircuit

variable {n : ℕ}

/-- The value on a wire, given the input `x` and gate values `val`. -/
def wireVal (Γ : BoolCircuit n) (x : Fin n → Bool) (val : Fin Γ.size → Bool) :
    Fin n ⊕ Fin Γ.size → Bool
  | Sum.inl i => x i
  | Sum.inr j => val j

/-- `val` is the evaluation of `Γ` on input `x`: every gate's value is its function applied to the
values on its wires. -/
def IsEval (Γ : BoolCircuit n) (x : Fin n → Bool) (val : Fin Γ.size → Bool) : Prop :=
  ∀ j : Fin Γ.size, val j = Γ.fn j (fun t => Γ.wireVal x val ((Γ.srcs j).get t))

/-- `Γ` computes `f` exactly: on every input its output wire carries `f x`. -/
def Computes (Γ : BoolCircuit n) (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ x : Fin n → Bool, ∃ val : Fin Γ.size → Bool, Γ.IsEval x val ∧ Γ.wireVal x val Γ.out = f x

/-- Every gate of `Γ` belongs to the gate set `G`. -/
def UsesGates (Γ : BoolCircuit n) (G : (k : ℕ) → ((Fin k → Bool) → Bool) → Prop) : Prop :=
  ∀ j : Fin Γ.size, G _ (Γ.fn j)

/-- `Γ` has depth at most `d`: every path from an input to a gate passes through at most `d`
gates. -/
def DepthLE (Γ : BoolCircuit n) (d : ℕ) : Prop :=
  ∃ lev : Fin Γ.size → ℕ, (∀ j, 1 ≤ lev j ∧ lev j ≤ d) ∧
    ∀ j j' : Fin Γ.size, Sum.inr j' ∈ Γ.srcs j → lev j' < lev j

/-- The number of output wires of the input variable or gate `u` (with multiplicity). -/
def outWires (Γ : BoolCircuit n) (u : Fin n ⊕ Fin Γ.size) : ℕ :=
  ∑ j : Fin Γ.size, (Γ.srcs j).count u

/-- The fanout of `Γ`: the maximal number of output wires of an input variable or a gate. -/
def fanout (Γ : BoolCircuit n) : ℕ :=
  Finset.univ.sup Γ.outWires

end BoolCircuit

/-- The negation gate `¬`. -/
def IsNotGate (k : ℕ) (g : (Fin k → Bool) → Bool) : Prop :=
  ∃ h : k = 1, g = fun y => !(y ⟨0, by omega⟩)

/-- The `AND_k` gate. -/
def andGate (k : ℕ) (y : Fin k → Bool) : Bool := decide (∀ i, y i = true)

/-- The `OR_k` gate. -/
def orGate (k : ℕ) (y : Fin k → Bool) : Bool := decide (∃ i, y i = true)

/-- The gate set `{¬, AND, OR}` of `AC⁰` (p. 9). -/
def acGates (k : ℕ) (g : (Fin k → Bool) → Bool) : Prop :=
  IsNotGate k g ∨ g = andGate k ∨ g = orGate k

/-- The gate set `{¬, AND, OR, MOD_m}` of `AC⁰[m]` (p. 9), `MOD_m` with residue `1` (p. 8). -/
def acModGates (m : ℕ) (k : ℕ) (g : (Fin k → Bool) → Bool) : Prop :=
  acGates k g ∨ g = modOneFn m k

/-- The gate set `{¬, (Th_{≥t})_{t≥0}}` of `TC⁰` (p. 9). -/
def tcGates (k : ℕ) (g : (Fin k → Bool) → Bool) : Prop :=
  IsNotGate k g ∨ ∃ t : ℕ, g = thFn k t

/-- Symmetric gates: every symmetric Boolean function of any arity (Theorem 21, p. 16). -/
def symGates (k : ℕ) (g : (Fin k → Bool) → Bool) : Prop :=
  IsSymmetric g

/-- `L` is exactly decided by constant-depth polynomial-size circuits over the gate set `G`. -/
def InClassicalClass (G : (k : ℕ) → ((Fin k → Bool) → Bool) → Prop)
    (L : (n : ℕ) → (Fin n → Bool) → Bool) : Prop :=
  ∃ d K : ℕ, ∀ n : ℕ, ∃ Γ : BoolCircuit n,
    Γ.UsesGates G ∧ Γ.DepthLE d ∧ Γ.size ≤ K * (n + 1) ^ K ∧ Γ.Computes (L n)

/-- `L ∈ AC⁰` (p. 9). -/
def InAC0 (L : (n : ℕ) → (Fin n → Bool) → Bool) : Prop := InClassicalClass acGates L

/-- `L ∈ AC⁰[m]` (p. 9). -/
def InAC0Mod (m : ℕ) (L : (n : ℕ) → (Fin n → Bool) → Bool) : Prop :=
  InClassicalClass (acModGates m) L

/-- `L ∈ ACC⁰ = ⋃_{m ≥ 2} AC⁰[m]` (p. 9). -/
def InACC0 (L : (n : ℕ) → (Fin n → Bool) → Bool) : Prop := ∃ m : ℕ, 2 ≤ m ∧ InAC0Mod m L

/-- `L ∈ TC⁰` (p. 9). -/
def InTC0 (L : (n : ℕ) → (Fin n → Bool) → Bool) : Prop := InClassicalClass tcGates L

/-- `L` is exactly computed by constant-depth polynomial-size classical circuits of symmetric gates
(Theorem 21, p. 16). -/
def InSymCircuits (L : (n : ℕ) → (Fin n → Bool) → Bool) : Prop := InClassicalClass symGates L

end QACTC0


