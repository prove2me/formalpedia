-- Prove2me | Definitions.hex_13.hex_1d.Def_CatalyticNC2_Circuit
-- name    : CatalyticNC2_Circuit
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-14T06:40:59.156482+00:00
-- url     : https://prove2.me/theorems/131d8313-52f2-57ec-913b-5cc0d222758e
-- title:
--   Explicit fan-in-2 Boolean circuits, depth, and circuit-evaluation instances
-- statement:
--   This file fixes the objects of the circuit evaluation problem: explicit circuits of fan-in two, their depth, and the bit string given to a machine.
--
--   A **gate** is one of
--
--   1. an input gate $\mathrm{in}(i)$, which reads input bit $x_i$ (bits are numbered from $0$);
--   2. a constant gate, with value $0$ or $1$;
--   3. an operation gate $\mathrm{op}(f,\ell,r)$, which applies an arbitrary function $f:\{0,1\}^2\to\{0,1\}$ to the values of gates number $\ell$ and $r$.
--
--   A **circuit** $C$ is a finite list of gates, numbered from $0$. For an input $x$, a depth budget $d$ and a gate number $g$, the partial value $\operatorname{val}_d(C,x,g)$ is defined by recursion on $d$:
--
--   $$\operatorname{val}_d(g)=\begin{cases}x_i & g=\mathrm{in}(i),\ i<|x|,\\ \beta & g=\text{constant }\beta,\\ f\bigl(\operatorname{val}_{d-1}(\ell),\operatorname{val}_{d-1}(r)\bigr) & g=\mathrm{op}(f,\ell,r),\ d\ge 1,\text{ both values defined,}\end{cases}$$
--
--   and it is undefined in every other case (no such gate, an input gate reading past the end of $x$, an operation gate at budget $0$, or an undefined predecessor). So $\operatorname{val}_d(g)$ is defined exactly when gate $g$ has depth at most $d$, where input and constant gates have depth $0$ and an operation gate has depth one more than the larger depth of its two predecessors.
--
--   An **instance** $I=(D,C,x,o)$ is a depth bound, a circuit, an input and an output gate number. It is **valid** when $o<|C|$ and $\operatorname{val}_D(C,x,g)$ is defined for every $g<|C|$, that is, when every gate has depth at most $D$. Its **value** is $\operatorname{val}_D(C,x,o)$.
--
--   With $\langle k\rangle=1^k0$ the unary code of $k$, the **encoding** is
--
--   $$\operatorname{enc}(I)=\langle D\rangle\,\langle |C|\rangle\,\operatorname{enc}(g_0)\cdots\operatorname{enc}(g_{|C|-1})\,\langle |x|\rangle\,x\,\langle o\rangle,$$
--
--   where $\operatorname{enc}(\mathrm{in}(i))=00\langle i\rangle$, $\operatorname{enc}(\text{constant }\beta)=01\beta$, and $\operatorname{enc}(\mathrm{op}(f,\ell,r))=1\,f(0,0)\,f(0,1)\,f(1,0)\,f(1,1)\,\langle\ell\rangle\langle r\rangle$.
--
--   These are the inputs of the main tradeoff theorem and of both parts of Theorem 2, and they can serve any other statement about evaluating explicit bounded-depth circuits.
--
--   **Formalization Note** The gate list need not be in topological order; a cycle or a dangling reference simply leaves the gates involved without a value, which makes the instance invalid. Unary gates are operation gates whose function ignores one argument. The value of an invalid instance is set to $0$ and is never used. The source does not fix an encoding; unary numbers change the input length polynomially.
-- source:
--   Ryan Williams (proofs by GPT and Claude, most writing by Gemini), NC2 is in Almost Catalytic Logspace, note dated December 13, 2026, https://people.csail.mit.edu/rrw/ai-findings/catalytic-logspace-circuits.pdf, p. 1, Theorem 1 (the objects it quantifies over) and p. 8, proof of Theorem 1, paragraph "Synchronous unrolling"

import Mathlib

namespace CatalyticNC2

/-- A gate of a fan-in-2 Boolean circuit. Gates are named by their position
(starting from 0) in the circuit's gate list. -/
inductive Gate where
  /-- Reads input bit number `i`. -/
  | input (i : ℕ)
  /-- A constant. -/
  | const (b : Bool)
  /-- Applies the Boolean operation `f` to the values of gates `l` and `r`. -/
  | op (f : Bool → Bool → Bool) (l r : ℕ)

/-- An explicit circuit is its list of gates. No topological order is assumed. -/
abbrev Circuit := List Gate

/-- `C.valueWithin x d g` is the value of gate `g` on the input `x` when gate `g`
exists and has depth at most `d`, and `none` otherwise. Input and constant gates
have depth 0; an operation gate has depth one more than the larger depth of its two
predecessors. An input gate that reads past the end of `x` has no value. -/
def Circuit.valueWithin (C : Circuit) (x : List Bool) : ℕ → ℕ → Option Bool
  | 0, g =>
    match C[g]? with
    | some (.input i) => x[i]?
    | some (.const b) => some b
    | _ => none
  | d + 1, g =>
    match C[g]? with
    | some (.input i) => x[i]?
    | some (.const b) => some b
    | some (.op f l r) =>
      (Circuit.valueWithin C x d l).bind fun a =>
        (Circuit.valueWithin C x d r).map fun b => f a b
    | none => none

/-- A circuit-evaluation instance: a depth bound `D`, the gate list, the input
bits, and the index of the designated output gate. -/
structure Instance where
  depthBound : ℕ
  gates : Circuit
  input : List Bool
  output : ℕ

/-- The instance is well formed: the output gate exists, and every gate of the
circuit has depth at most the stated bound (so every gate has a value). -/
def Instance.Valid (I : Instance) : Prop :=
  I.output < I.gates.length ∧
    ∀ g < I.gates.length, (I.gates.valueWithin I.input I.depthBound g).isSome

/-- The value of the designated output gate (`false` if it has none). -/
def Instance.value (I : Instance) : Bool :=
  (I.gates.valueWithin I.input I.depthBound I.output).getD false

/-- Unary code of a natural number: `k` ones followed by a zero. -/
def unary (k : ℕ) : List Bool := List.replicate k true ++ [false]

/-- Self-delimiting code of a gate. An operation gate lists the truth table of
`f` in the order `f 0 0, f 0 1, f 1 0, f 1 1`. -/
def Gate.encode : Gate → List Bool
  | .input i => [false, false] ++ unary i
  | .const b => [false, true, b]
  | .op f l r =>
    [true, f false false, f false true, f true false, f true true] ++ unary l ++ unary r

/-- The bit string handed to the machine: depth bound, number of gates, the gates
in order, number of input bits, the input bits, and the output gate index. -/
def Instance.encode (I : Instance) : List Bool :=
  unary I.depthBound ++ unary I.gates.length ++ I.gates.flatMap Gate.encode ++
    unary I.input.length ++ I.input ++ unary I.output

end CatalyticNC2


